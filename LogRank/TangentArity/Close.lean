module
public import LogRank.TangentArity.MeanBound

/-! Stability of small marginal tests under normalized Frobenius errors. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X} {u : Signal μ I}
  {k q K D e R δ : ℝ} {b p m₀ A B t : ℕ}
  {W : Fin t → Type} [∀ i, Fintype (W i)]
  {G : Matrix (∀ i, W i) I ℝ}
  {F : Matrix (∀ i, W i) I ℝ}

lemma axis_norm (i : Fin t) {v : I → ℝ} {z : W i → ℝ} (hz : vnorm z ≤ 1) :
    vnorm (test (face G i) v z) ≤ vnorm (G *ᵥ v) := by
  have hv : vnorm (face G i *ᵥ v) ≤ vnorm (G *ᵥ v) := by
    rw [face,← mulVec_mulVec]
    simpa only [one_mul] using (Op.push (Equiv.piSplitAt i W).injective).apply (G *ᵥ v)
  simpa only [test,mul_one] using (block_op hv).transpose.eval hz

lemma axis_gap (i : Fin t) (v : I → ℝ) (z : W i → ℝ) :
    test (face (F-G) i) v z = test (face F i) v z - test (face G i) v z := by
  funext w
  simp only [test_apply,face,Matrix.mul_sub,sub_mulVec,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma axis_gap_sq (i : Fin t) (v : I → ℝ) {z : W i → ℝ} (hz : vnorm z ≤ 1) :
    vnorm (test (face G i) v z)^2 ≤
      2 * (vnorm (test (face F i) v z)^2 + vnorm ((F-G) *ᵥ v)^2) := by
  have he := vnorm_sub (test (face F i) v z) (test (face (F-G) i) v z)
  rw [axis_gap,sub_sub_cancel] at he
  have hb := axis_norm (G:=F-G) i (v:=v) hz
  rw [axis_gap] at hb
  refine (pow_le_pow_left₀ (vnorm_nn _) (he.trans (add_le_add le_rfl hb)) 2).trans ?_
  nlinarith only [sq_nonneg (vnorm (test (face F i) v z) - vnorm ((F-G) *ᵥ v))]

lemma axis_mean (i : Fin t) {z : W i → ℝ} (hz : vnorm z ≤ 1)
    (ht : quad (front u (face F i)) z ≤ 4*δ^2)
    (he : μ.E (fun x => vnorm ((F-G) *ᵥ u.v x)^2) ≤ 24*δ^2) :
    quad (front u (face G i)) z ≤ 100*δ^2 := by
  rw [front_quad] at ht ⊢
  refine (μ.E_mono (fun x _ => axis_gap_sq (F:=F) (G:=G) i (u.v x) hz)).trans ?_
  rw [Law.E_mul_left,Law.E_add]
  unfold test
  linarith only [ht,he,sq_nonneg δ]

def Paired (u : Signal μ I) (F : Matrix (∀ i, W i) I ℝ) (δ R : ℝ) (x : X) : Prop :=
  ∀ v : ∀ i, W i → ℂ, (∀ i, cnorm (v i) ≤ 1) →
    (∀ i b, quad (front u (face F i)) (axisPart (v i) b) ≤ 4*δ^2) →
    ‖lift (F *ᵥ u.v x) ⬝ᵥ product v‖ ≤ R

lemma cprod_one {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ i, Fintype (V i)]
    {v : ∀ i, V i → ℂ} (hv : ∀ i, cnorm (v i) ≤ 1) : cnorm (product v) ≤ 1 := by
  rw [cproduct_norm]
  exact prod_le_one₀ (fun _ _ => cnorm_nn _) (fun i _ => hv i)

lemma stable_pair {x : X} (h : Restricted u G δ R x)
    (he : μ.E (fun x => vnorm ((F-G) *ᵥ u.v x)^2) ≤ 24*δ^2)
    (hx : vnorm ((F-G) *ᵥ u.v x) ≤ 5*δ) :
    Paired u F δ (2^t*R+5*δ) x := by
  intro v hv ht
  have h₀ := h.complex v hv (fun i b =>
    axis_mean i ((axisPart_norm _ b).trans (hv i)) (ht i b) he)
  have h₁ : ‖lift ((F-G) *ᵥ u.v x) ⬝ᵥ product v‖ ≤ 5*δ := by
    refine (cs _ _).trans ?_
    rw [cnorm_lift]
    exact (mul_le_of_le_one_right (vnorm_nn _) (cprod_one hv)).trans hx
  rw [sub_mulVec,lift_sub,sub_dotProduct] at h₁
  exact (norm_le_norm_sub_add _ (lift (G *ᵥ u.v x) ⬝ᵥ product v)).trans
    ((add_le_add h₁ h₀).trans_eq (add_comm _ _))

theorem NoProduct.close (g : Room k q) (h : NoProduct u q p b m₀ A)
    (hc : Scalar μ k 1 u.v) (hu : u.ensemble.Isotropic 2)
    (ht : 2 ≤ t) (hp : t ≤ p) (hq : (t:ℝ) ≤ q)
    (hd : ∀ i, Fintype.card (W i) ≤ Fintype.card I ^ b)
    {P : ℝ} (hf : Op F P) (hg : Op G R) (hr : 1 ≤ R)
    (herr : hs2 (F-G) ≤ 12*Fintype.card I*δ^2)
    (hs : P+R ≤ q) (he : 1/q ≤ δ) :
    Usual μ q 19998 (Paired u F δ (2^t*(R/(m₀:ℝ)^(t^A) + t*(20*δ))+5*δ)) := by
  have hh := h.restrict g hc ht hp hq hd hg hr (by linarith only [hs,hf.nn]) he
  have hm := image_mean hu herr
  have hn := error_usual g hc ((hf.sub hg).mono hs) he hm
  exact (hh.and (hn.weaken g (by decide)) g).mono fun x _ hx => stable_pair hx.1 hm hx.2

end LogRank.TangentArity.Cut
