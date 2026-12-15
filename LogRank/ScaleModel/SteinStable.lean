module
public import LogRank.ScaleModel.ReadRoles

/-! The residual recurrence persists under all subsequent changes of law. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine
variable {X Z I J H A : Type} [Fintype X] [Fintype Z] [Fintype H]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε r : ℝ}

omit [Fintype I] in
lemma loose_update {f : I → Role A H} (hf : ∀ i, Loose (f i))
    (i : I) {t : Role A H} (ht : Loose t) : ∀ j, Loose (Function.update f i t j) := by
  intro j
  by_cases hj : j=i
  · rw [hj,Function.update_self]; exact ht
  · rw [Function.update_of_ne hj]; exact hf _

namespace ReplaceData.Checks
variable (q : b.Checks G R τ δ κ ε)
include q

lemma B0X : PowerLimit b.baseCost 1 b.B₀ := by
  apply q.B1X.mono (zero_le_one.trans q.hB₀)
  nlinarith only [q.hB₀,b.s.bound_ge,q.hB₁]

lemma stableCost : (2+b.B₀^2*b.m)*(R*R*(2*κ)) ≤ τ := by
  have h₂ := q.X 2 (by norm_num) (by norm_num)
  have ht := q.X_le_G ((h₂.add ((q.B0X.pow 2).mul q.mX)).mul h₂) (by omega)
  have hr := q.R0
  have hk := q.hκ
  refine le_trans ?_ (q.small.trans (q.omegaBound.trans q.hδ'))
  calc
    _ = ((2+b.B₀^2*b.m)*2)*(R^2*κ) := by ring
    _ ≤ R^2*(R^2*κ) :=
      mul_le_mul_of_nonneg_right
        (ht.trans (q.GR.trans (le_self_pow₀ q.R1 (by decide)))) (by positivity)
    _ = _ := by ring

end ReplaceData.Checks
namespace Scenario.Prepared
variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
include h

lemma partner_unit (t : Role T.Labels C.H) (x : X) (hx : 0 < μ x) :
    vnorm (t.partner (D.r x) (D.w x)) ≤ 2 := by
  cases t with
  | F => exact (h.valid.combined x hx).trans (by norm_num)
  | _ => exact h.valid.fit x hx

include q
lemma pair_stable (hn : Shift μ ν (b.s.K^b.late))
    (hm : Fintype.card I + Fintype.card J ≤ b.m)
    {f : I → Role T.Labels C.H} {g : J → Role T.Labels C.H}
    (hf : ∀ i, Loose (f i)) (hg : ∀ j, Loose (g j))
    {A : Matrix (J → Z) (I → Z) ℝ} (ha : Small A) (i : I) (j : J) :
    let p := fun ρ => μ.E fun y =>
      observed ρ D.fields A (Function.update f i (.fixed (D.r y)))
        (Function.update g j (.fixed ((g j).partner (D.r y) (D.w y))))
    |p ν - p μ| ≤ R*R*(2*κ) := by
  dsimp only
  rw [← Law.E_sub]
  apply (μ.abs_E_le _).trans
  refine μ.E_le_of_forall_le fun y hy => ?_
  exact h.stable_words q hn hm
    (loose_update hf i (t := .fixed (D.r y)) ((h.valid.residual y hy).trans (by norm_num)))
    (loose_update hg j (t := .fixed ((g j).partner (D.r y) (D.w y))) (h.partner_unit _ y hy)) ha

lemma stein_stable (hn : Shift μ ν (b.s.K^b.late))
    (hs : Stein μ μ D.fields D.r D.w b.B₀ b.m r) :
    Stein μ ν D.fields D.r D.w b.B₀ b.m (r+τ) := by
  intro I J _ _ _ _ hm f g hf hg A ha i hi
  let p := fun (ρ : Law X) (j : J) => μ.E fun y =>
    observed ρ D.fields A (Function.update f i (.fixed (D.r y)))
      (Function.update g j (.fixed ((g j).partner (D.r y) (D.w y))))
  let S := univ.filter (fun j => (g j).active)
  let k := R*R*(2*κ)
  have hk : 0 ≤ k := by have := q.hκ; have := q.R0; unfold k; positivity
  have hf' := fun j => loose_valid (hf j)
  have hg' := fun j => loose_valid (hg j)
  have h1 := h.stable_words q hn hm hf' hg' ha
  have h2 := h.stable_words q hn hm (loose_update hf' i (t := .G) trivial) hg' ha
  have h3 : |∑ j ∈ S, p ν j - ∑ j ∈ S, p μ j| ≤ b.m*k := by
    rw [← sum_sub_distrib]
    exact (abs_sum_bound S (fun j _ => h.pair_stable q hn hm hf' hg' ha i j)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_univ S).trans (by omega))) hk)
  have h4 : |b.B₀^2 * (∑ j ∈ S, p ν j) - b.B₀^2 * ∑ j ∈ S, p μ j| ≤ b.B₀^2*(b.m*k) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hh := hs hm f g hf hg A ha i hi
  have h5 := q.stableCost
  unfold S p k at h4
  rw [abs_le] at h1 h2 h4 hh ⊢
  constructor <;> linarith only [h1,h2,h4,hh,h5]

end Scenario.Prepared
end LogRank.ScaleModel
