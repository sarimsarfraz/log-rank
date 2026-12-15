module
public import LogRank.TangentCoarse.Input

/-!
# Mark selection in a residual trial
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν ρ : Law X} {u : Signal μ U} {v : Signal ν V}
    {r : X → U → ℝ} {K D σ a : ℝ} {Q L : ℕ}

structure Ready (v : Signal ν V) (K D σ a : ℝ) (Q : ℕ) : Prop where
  lower : K^rate ≤ (Fintype.card V:ℝ)
  dim : (Fintype.card V:ℝ) ≤ K^D
  scalar : Scalar ν K (a-8*σ) v.v
  powers : Powers ν K (a-8*σ) Q v.v
  iso : v.ensemble.Isotropic 2
  flat : Flat ν v.v (tiny K σ)

lemma mark_weight (hd : 0 < (Fintype.card U:ℝ))
    (he : (3/4:ℝ)*Fintype.card U ≤ (Fintype.card V:ℝ)) (hf : Fintype.card V ≤ Fintype.card U) :
    3/8 ≤ (Fintype.card V:ℝ)*(1/(2*Fintype.card U:ℝ)) ∧
    (Fintype.card V:ℝ)*(1/(2*Fintype.card U:ℝ)) ≤ 1 := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),div_le_one (by positivity)]
  constructor <;> linarith only [he,hd,Nat.cast_le (α := ℝ) |>.mpr hf]

lemma Input.mark_dim (h : Input u K D σ a) (q : Slack K σ)
    (he : (3/4:ℝ)*Fintype.card U ≤ (Fintype.card V:ℝ)) :
    K^rate ≤ (Fintype.card V:ℝ) := by
  have hk := rpow_nonneg q.k0.le rate
  have hh : 2*K^rate ≤ K^(0.01:ℝ) :=
    q.pay (by linarith only [q.lle]) (by unfold rate; linarith only [q.le])
  linarith only [hk,hh,h.lower,he]

lemma Input.nearby (h : Input u K D σ a) (q : Slack K σ)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hρ : Shift μ ρ (K^(a-2*σ)/2))
    (hr : Bdd ρ r 1) (hs : Bdd ρ (r-u.v) (1/100)) (hν : Shift ρ ν (K^(a-3*σ))) :
    Flat ν r (1/16) := by
  have hμ : Shift μ ν (K^(a-2*σ)) :=
    hρ.step hν (by
      have hw := q.pay (a := a-3*σ) (c := a-2*σ)
        (by linarith only [q.lle] : 2*tiny K σ ≤ 1) (by linarith)
      linarith only [hw])
  have hf := h.future q ha ha' hμ
  refine (hf.transfer (cov_dist (hr.shift hν) ((signal_bdd u).shift hμ) (hs.shift hν))).mono ?_
  linarith only [q.lle,q.lpow (by decide : 1 ≤ 12)]

private lemma combine_errors {f g h : X → V → ℝ} {b c : ℝ}
    (h₁ : Bdd μ (f-g) b) (h₂ : Bdd μ (g-h) c) :
    Bdd μ (f-h) (b+c) := by
  simpa only [sub_add_sub_cancel] using h₁.add h₂


/-- After a nearly uniform residual is found, keep most of its coordinates,
whiten them and regularize its powers before the final isotropic trim. -/
theorem Input.mark (h : Input u K D σ a) (q : Slack K σ)
    (hg : Regularization L) (hd : 2 ≤ D) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hl : (2+log 3+log (2*D)+1/σ)^L ≤ log K)
    (hp : regSize D Q σ ^ L ≤ log K) (hQ : (Q:ℝ)*tiny K σ ≤ 1)
    (hρ : Shift μ ρ (K^(a-2*σ)/2)) (hr : Bdd ρ r 1) (hs : Bdd ρ (r-u.v) (1/100)) :
    ∃ (ν : Law X) (V : Type) (_ : Fintype V) (v : Signal ν V) (A : Matrix V U ℝ) (w : ℝ),
      Shift ρ ν (4*K^(a-3*σ)) ∧ Ready v K D σ a Q ∧ Fintype.card V ≤ Fintype.card U ∧
      Op A 1 ∧ 1/2 ≤ w ∧ w ≤ 1 ∧
      Bdd ν (v.v - fun x => w⁻¹ • (A *ᵥ r x)) (tiny K σ) := by
  have hσ := q.pos
  have hσ' := q.le
  have hu : 0 < (Fintype.card U:ℝ) := (rpow_pos_of_pos q.k0 _).trans_le h.lower
  obtain ⟨ν₁,h₁,hc⟩ := reg_one hg q.two (by linarith : 1 ≤ D)
    (by linarith : 0 < a-4*σ) (by linarith : a-4*σ < a-3*σ)
    (by linarith) (by ring) hl h.dim hr
  obtain ⟨V,hV,A,hA,hE,hsize,hsize'⟩ := (h.nearby q ha ha' hρ hr hs h₁).residual hu
  obtain ⟨hw₁,hw₂⟩ := mark_weight hu hsize hsize'
  let w := √((Fintype.card V:ℝ)*(1/(2*Fintype.card U:ℝ)))
  have hw : w^2 = (Fintype.card V:ℝ)*(1/(2*Fintype.card U:ℝ)) := sq_sqrt (by positivity)
  have hw' : 1/2 ≤ w := le_of_sq_le_sq (by rw [hw]; linarith) (sqrt_nonneg _)
  have hb : Bdd ν₁ (fun x => A *ᵥ r x) 1 := fun x hx =>
    (vnorm_small hA.small _).trans (hr x (h₁.support hx))
  obtain ⟨ν₂,v₀,h₂,hc₂,hf₂,he₂⟩ := normalize_flat q (by linarith) (by linarith)
    (hA.scalar hc) hb hE hw (by linarith) (by rw [hw]; linarith only [q.lle,hw₁])
  have hdim := (Nat.cast_le.mpr hsize').trans h.dim
  obtain ⟨ν₃,h₃,hc₃,hp₃⟩ := reg_powers hg q.two (by linarith : 1 ≤ D)
    (by linarith : 0 < a-7*σ) (by linarith : a-7*σ < a-6*σ)
    (by linarith) (by ring) hp hdim v₀
  have hf₃ : Flat ν₃ v₀.v (tiny K σ ^ 10) := by
    have hg := q.stable (by linarith) (by linarith) (signal_bdd v₀) hc₂
      (h₃.mono (rpow_le_rpow_of_exponent_le q.k1 (by linarith only [hσ])))
    refine (hf₂.transfer hg).mono ?_
    linarith only [q.lpow (by decide : 16 ≤ 50),
      q.absorb (by norm_num : (2:ℝ) ≤ 10^6) (by decide : 10 < 16)]
  obtain ⟨ν,v,h₄,hc₄,hp₄,hi,hf,he⟩ := trim_powers q (by linarith) (by linarith)
    (restrictSignal v₀ h₃.change.ac) hc₃ hp₃ hf₃ hQ
  rw [show a-7*σ-σ = a-8*σ by ring] at hc₄ hp₄
  refine ⟨ν,V,hV,v,A,w,?_,⟨h.mark_dim q hsize,hdim,hc₄,hp₄,hi,hf⟩,hsize',hA,hw',?_,?_⟩
  · refine (((h₁.trans h₂).trans h₃).trans h₄).mono ?_
    linarith only [one_le_rpow q.k1 (by linarith : 0 ≤ a-3*σ),
      rpow_le_rpow_of_exponent_le q.k1 (by linarith : a-6*σ ≤ a-3*σ)]
  · exact le_of_sq_le_sq (by rw [hw,one_pow]; exact hw₂) zero_le_one
  · have he' : Bdd ν (v.v - v₀.v) (2*tiny K σ^2) := he
    have hh : Bdd ν (v₀.v - fun x => w⁻¹ • (A *ᵥ r x)) (tiny K σ^18) :=
      he₂.shift (h₃.trans h₄)
    refine (combine_errors he' hh).mono ?_
    linarith only [q.lpow (by decide : 2 ≤ 18),
      q.absorb (by norm_num : (3:ℝ) ≤ 10^6) (by decide : 1 < 2)]

end LogRank.TangentCoarse

