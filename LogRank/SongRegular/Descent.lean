module

public import LogRank.SongRegular.Shrink

/-!
# Trimming a deficient direction decreases the joint objective
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Adaptive
open Entropy Entropy.Law PowersEntropy Matrix Finset Real Gram
open scoped Classical Matrix ComplexOrder

variable {X α ι : Type} [Fintype X] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {a : X → α → ℝ} {p₀ p q : Law X} {R T : Mat α} {ε V : ℝ}

variable {δ : ℝ} {w : α → ℝ}

/-- On all linear functionals pulled back through U, the uncorrected second moment
dominates four times the correction. -/
structure Fits (a : X → α → ℝ) (p : Law X) (ε : ℝ) (R U : Mat α) : Prop where
  fix_rows : ∀ x, 0 < p x → U *ᵥ a x = a x
  lower : ∀ v, 4 * ε * quad R (Uᵀ *ᵥ v) ≤ quad (second p a) (Uᵀ *ᵥ v)

omit [DecidableEq α] in
lemma trim (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hsmall : quad (second p a) w ≤ 4 * δ^3) :
    ∃ q : Law X, q.AC p ∧ (∀ x, 0 < q x → (a x ⬝ᵥ w)^2 ≤ δ/4) ∧ q.KL p ≤ 32*δ^2 := by
  let E := fun x => (a x ⬝ᵥ w)^2 ≤ δ/4
  have hm : δ/4 * (1 - p.prob E) ≤ quad (second p a) w := by
    rw [p.prob_E,quad_second]
    have h := p.E_mono (f := fun x => δ/4 * (1 - (if E x then 1 else 0)))
        (g := fun x => (a x ⬝ᵥ w)^2) (by
      intro x _
      split
      · rw [sub_self,mul_zero]; exact sq_nonneg _
      · rename_i hx
        rw [sub_zero,mul_one]
        exact le_of_not_ge hx)
    rw [E_mul_left,E_sub,E_const] at h
    exact h
  have hle : 1 - p.prob E ≤ 16 * δ^2 := by
    apply le_of_mul_le_mul_left _ hδ
    linarith only [hm,hsmall]
  have hh : 1/2 ≤ p.prob E := by
    linarith only [hle,pow_le_pow_left₀ hδ.le hδ' 2]
  have he : 0 < p.prob E := by linarith only [hh]
  have hc := p.condition_pos_iff E he
  refine ⟨p.condition E,fun x hx => ((hc x).mp hx).1,fun x hx => ((hc x).mp hx).2,?_⟩
  have hkl : (p.condition E).KL p = -log (p.prob E) := by
    rw [KL,← (p.condition E).E_const (-log _)]
    refine E_congr _ fun x hx => ?_
    obtain ⟨hy,hE⟩ := (hc x).mp hx
    rw [p.condition_apply E he,ite_eq_left hE,log_div hy.ne' he.ne']
    ring
  rw [hkl,← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr he)).trans ?_
  rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ he]
  linarith only [hle,mul_le_mul_of_nonneg_left hh (sq_nonneg δ)]

omit [DecidableEq α] in
lemma rescale_failure {U : Mat α} (hR : R.PosDef) {v : α → ℝ}
    (hf : quad (second p a) (Uᵀ *ᵥ v) < 4 * ε * quad R (Uᵀ *ᵥ v)) :
    ∃ w : α → ℝ, quad R w = 1 ∧ quad (second p a) w ≤ 4 * ε ∧
      ∀ z, U *ᵥ z = 0 → z ⬝ᵥ w = 0 := by
  let y := Uᵀ *ᵥ v
  have hs : 0 < quad R y := by
    refine lt_of_le_of_ne (quad_nonneg hR.posSemidef y) fun he => ?_
    change quad (second p a) y < 4 * ε * quad R y at hf
    rw [← he,mul_zero] at hf
    exact (quad_nonneg (second_psd a p) y).not_gt hf
  refine ⟨(√(quad R y))⁻¹ • y,?_,?_,fun z hz => ?_⟩
  · rw [quad_scale,inv_pow,sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']
  · rw [quad_scale,inv_pow,sq_sqrt hs.le,inv_mul_le_iff₀ hs,mul_comm (quad _ _)]
    exact hf.le
  · rw [dotProduct_smul,show y = Uᵀ *ᵥ v from rfl,mv_dot,transpose_transpose,hz,
      zero_dotProduct,smul_zero]

lemma Stable.fits (h : Stable a p₀ p ε V R T) (hc : Cover a p R)
    (hV : 0 < V) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hε : ε = δ^3)
    (hd : δ * Fintype.card α ≤ 1/100) (hv : δ * V ≤ 1/100)
    (hnear : ∀ (q : Law X) (S : Mat α), q.AC p₀ → Cover a q S →
      cost a p₀ p ε V R ≤ cost a p₀ q ε V S + 1/20) :
    ∃ U, Fits a p ε R U := by
  obtain ⟨b,U,hU,hb⟩ := hc.projection
  refine ⟨U,hU,fun v => ?_⟩
  by_contra! hf
  obtain ⟨w,hw,hs,hkill⟩ := rescale_failure h.pd hf
  obtain ⟨q,hq,hsmall,hkl⟩ := trim hδ hδ' (hε ▸ hs : quad (second p a) w ≤ 4*δ^3)
  have hS := shrink_pd h.pd hw hδ
  have hcov : Cover a q (shrink R δ w) := by
    refine ⟨hS,fun x hx => shrink_interior h.pd hw hδ (hc.rows x (hq x hx)) (hsmall x hx),
      eq_top_iff.mpr ?_⟩
    rw [← b.span_eq]
    refine Submodule.span_mono fun z ⟨i,hi⟩ => ?_
    rw [← hi]
    exact shrink_exterior h.pd hw hδ (hb i).1 ((hb i).2.imp_right (hkill (b i)))
  have halt := hnear q _ (hq.trans h.ac) hcov
  have hcmp := h.compare (by rw [hε]; positivity) hq hS
  have hdec := h.shrink_trace hw hs hδ hd
  linarith only [halt,hcmp,hdec,mul_le_mul_of_nonneg_left hkl hV.le,
    mul_le_mul_of_nonneg_left hv hδ.le,hδ']

end LogRank.SongZhang.Adaptive
