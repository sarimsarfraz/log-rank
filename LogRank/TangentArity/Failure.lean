module
public import LogRank.TangentArity.Faces
public import LogRank.TangentArity.Usual

/-! Contrapositive of the product alternative at a fixed tensor order. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune

variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X} {u : Signal μ I}
  {k q K D e R δ : ℝ} {b p m₀ A B t : ℕ}
  {W : Fin t → Type} [∀ i, Fintype (W i)]
  {G : Matrix (∀ i, W i) I ℝ}

def NoProduct (u : Signal μ I) (q : ℝ) (p b m₀ A : ℕ) : Prop :=
  ∀ {t : ℕ} {W : Fin t → Type} [∀ i, Fintype (W i)],
    2 ≤ t → t ≤ p → (∀ i, Fintype.card (W i) ≤ Fintype.card I ^ b) →
    ∀ G : Matrix (∀ i, W i) I ℝ, Op G 1 →
      (∀ i (z : W i → ℝ), μ.E (fun x => vnorm (contract i z (G *ᵥ u.v x))^2) ≤
        (1/q) * vnorm z^2) →
      Usual μ q 20000 (fun x => ∀ b : ∀ i, W i → ℝ,
        (∀ i, vnorm (b i) ≤ 1) → |(G *ᵥ u.v x) ⬝ᵥ product b| ≤ 1/(m₀:ℝ)^(t^A))

lemma failure (h : ¬ ProductWitness u K D e m₀ B A) (hk : 0 < K)
    (hp : (p:ℝ) ≤ (2+D/e)^B) (hb : b ≤ ⌈(m₀:ℝ)^((2+D/e)^B)⌉₊) :
    NoProduct u (K^(e/10^5)) p b m₀ A := by
  intro t W fW ht ht' hd G hg hm
  have hi : 0 < Fintype.card I := PowersEntropy.State.rank_pos u.ensemble.state
    |>.trans_le (rank_le_card_height _)
  have he : K^(-e/10^5) = 1/K^(e/10^5) := by rw [neg_div,rpow_neg hk.le,one_div]
  have hq : (K^(e/10^5))^20000 = K^(e/5) := by
    rw [← rpow_mul_natCast hk.le]
    congr 1
    norm_num
    ring
  rw [Usual,hq]
  by_contra! h'
  refine h ⟨t,W,fW,G,ht,(Nat.cast_le.mpr ht').trans hp,
    fun i => (hd i).trans (Nat.pow_le_pow_right hi hb),hg.small,by rwa [he],?_⟩
  refine h'.le.trans (μ.prob_mono ?_)
  intro x hx
  obtain ⟨v,hv,hv'⟩ := hx
  exact ⟨v,hv,hv'.le⟩

lemma NoProduct.bound (h : NoProduct u q p b m₀ A) (ht : 2 ≤ t) (hp : t ≤ p)
    (hd : ∀ i, Fintype.card (W i) ≤ Fintype.card I ^ b)
    (hg : Op G R) (hr : 1 ≤ R)
    {P : ∀ i, Mat (W i)} (hs : ∀ i, Op (P i) 1)
    (ha : ∀ i, ∃ H : High (front u (face G i)) (1/q), P i = 1-H.Q) :
    Usual μ q 20000 (fun x => ∀ v : ∀ i, W i → ℝ,
      (∀ i, vnorm (v i) ≤ 1) →
      |((tensorMap P * G) *ᵥ u.v x) ⬝ᵥ product v| ≤ R/(m₀:ℝ)^(t^A)) := by
  have hr' : 0 < R := by linarith
  have hu := h ht hp hd _ (normalize ((tensor_unit hs).on_left hg) hr')
    (compressed hs ha hr)
  refine hu.mono fun x _ hx v hv => ?_
  have he := hx _ hv
  rw [smul_mulVec,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr'),
    inv_mul_le_iff₀ hr',mul_one_div] at he
  exact he



def Restricted (u : Signal μ I) (G : Matrix (∀ i, W i) I ℝ) (δ R : ℝ) (x : X) : Prop :=
  ∀ v : ∀ i, W i → ℝ, (∀ i, vnorm (v i) ≤ 1) →
    (∀ i, quad (front u (face G i)) (v i) ≤ 100*δ^2) →
    |(G *ᵥ u.v x) ⬝ᵥ product v| ≤ R

lemma check_small (g : Room k q) (hd : 1/q ≤ δ)
    {i : Fin t} {v : W i → ℝ} {x : X} {Q : Mat (W i)}
    (h : Checked u (face G i) Q q x) (hv : vnorm v ≤ 1)
    (he : quad (front u (face G i)) v ≤ 100*δ^2) :
    vnorm (test (face G i) (u.v x) (Q *ᵥ v)) ≤ 20*δ := by
  have hq := g.pos
  have hp : 0 ≤ δ := (by positivity : 0 ≤ 1/q).trans hd
  have h₁ : 1/q^6 ≤ δ^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd 2)
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (g.mono (by decide))
  exact le_of_sq_le_sq ((h _ hv).trans (by nlinarith only [h₁,he,sq_nonneg δ])) (by positivity)

lemma restricted_pair (g : Room k q) (hd : 1/q ≤ δ)
    (H : ∀ i, High (front u (face G i)) (1/q))
    {x : X} (h : ∀ i, Checked u (face G i) (H i).Q q x)
    (he : ∀ v : ∀ i, W i → ℝ, (∀ i, vnorm (v i) ≤ 1) →
      |((tensorMap (fun i => 1-(H i).Q) * G) *ᵥ u.v x) ⬝ᵥ product v| ≤ R) :
    Restricted u G δ (R + t*(20*δ)) x := by
  intro v hv ht
  let P := fun i => 1-(H i).Q
  let w := fun i => P i *ᵥ v i
  have hw (i) : vnorm (w i) ≤ 1 := by simpa only [one_mul] using (H i).comp_op.eval (hv i)
  have hh : |(G *ᵥ u.v x) ⬝ᵥ product w| ≤ R := by
    have hs (i) : (P i)ᵀ = P i := by unfold P; rw [transpose_sub,transpose_one,(H i).symm]
    have he' := he v hv
    change |((tensorMap P * G) *ᵥ u.v x) ⬝ᵥ product v| ≤ R at he'
    rwa [← mulVec_mulVec,dotProduct_comm,mv_dot,tensorMap_transpose,funext hs,
      tensorMap_apply,dotProduct_comm] at he'
  have h₀ := telescope G (u.v x) hv hw
  have hl : ∑ i, vnorm (test (face G i) (u.v x) (v i - w i)) ≤ t * (20*δ) := by
    refine le_trans (b:=∑ _i : Fin t, 20*δ) (sum_le_sum fun i _ => ?_)
      (by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin])
    have hi : v i - w i = (H i).Q *ᵥ v i := by
      unfold w P
      rw [sub_mulVec,one_mulVec,sub_sub_cancel]
    rw [hi]
    exact check_small g hd (h i) (hv i) (ht i)
  have ha := abs_sub_abs_le_abs_sub ((G *ᵥ u.v x) ⬝ᵥ product v) ((G *ᵥ u.v x) ⬝ᵥ product w)
  linarith only [ha,h₀,hl,hh]



theorem NoProduct.restrict (g : Room k q) (h : NoProduct u q p b m₀ A)
    (hc : Scalar μ k 1 u.v) (ht : 2 ≤ t) (hp : t ≤ p) (hq : (t:ℝ) ≤ q)
    (hd : ∀ i, Fintype.card (W i) ≤ Fintype.card I ^ b)
    (hg : Op G R) (hr : 1 ≤ R) (hs : R ≤ q) (he : 1/q ≤ δ) :
    Usual μ q 19999 (Restricted u G δ (R/(m₀:ℝ)^(t^A) + t*(20*δ))) := by
  have hq' := g.pos
  have hδ : 0 < 1/q := by positivity
  let H := fun i => High.make (front_psd u (face G i)) hδ.le
  have hd' : R^2 ≤ (1/q)*q^25 := by
    refine (pow_le_pow_left₀ hg.nn hs 2).trans ?_
    rw [pow_succ' q 24,one_div,← mul_assoc,inv_mul_cancel₀ hq'.ne',one_mul]
    exact g.mono (by decide)
  have hu : Usual μ q 20000 (fun x => ∀ i, Checked u (face G i) (H i).Q q x) := by
    have h₀ := (Nat.cast_le.mpr (Fintype.card_fin t).le).trans hq
    refine Usual.every g (by decide) (h₀.trans g.short) fun i => ?_
    exact ((H i).check g hδ (axis_op hg i) hs hd' hc).trans
      (exp_le_exp.mpr (neg_le_neg (g.mono (by decide))))
  have hv := h.bound ht hp hd hg hr (P:=fun i => 1-(H i).Q) (fun i => (H i).comp_op)
    (fun i => ⟨H i,rfl⟩)
  exact (hu.and hv g).mono fun x _ hx => restricted_pair g he H hx.1 hx.2

end LogRank.TangentArity.Cut
