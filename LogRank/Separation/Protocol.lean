module
public import LogRank.Degree
public import LogRank.Separation.Indexed
public import LogRank.SimpleDegree.Probe
public import LogRank.ChartSpec

/-! Deducing the representation and communication bounds from multiplication identities. -/
@[expose] public section
noncomputable section
namespace LogRank.Separation
open Real Finset Subgroup
open scoped Classical Matrix

variable {G S I : Type} [Group G] [Group S]

open GroupEntropy SimpleDegree
variable [Finite S]

theorem size_le {H : Subgroup S} [IsMulCommutative H] {z : S} {X : Finset S}
    (hz : z ∈ H) (hne : z ≠ 1) (hx : Separated S H z X)
    {ι : Type} [Fintype ι] [DecidableEq ι] (U : URep S ι) (hu : Function.Injective U.mat) :
    X.card ≤ Fintype.card ι := by
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  refine probe_bound U H z hz (fun he => hne ((map_eq_one_iff _ hu).mp he)) Subtype.val ?_
  intro x y hxy
  obtain ⟨h,hh,he⟩ := hx x x.property y y.property (fun h => hxy (Subtype.ext h))
  exact ⟨x.val * h * x.val⁻¹,h,hh,inv_mul_cancel_right _ _,by rw [he,inv_mul_cancel_right]⟩

theorem quadratic (h : ManySeparated S) : QuadraticDegree S := by
  intro ι _ _ _ ρ hi hu
  obtain ⟨H,_,z,X,hz,hne,hx,hs,hc⟩ := h
  have he := size_le hz hne hs ⟨ρ,hu⟩ hi
  have hpos := card_pos.mpr hx
  have ht : log (2*(X.card:ℝ)) ≤ log (2*(Fintype.card ι:ℝ)) :=
    log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by norm_num))
  have hl : 0 ≤ log (2*(X.card:ℝ)) := le_trans (by norm_num) (TwoThirds.half_le_log hpos)
  exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl ht _) (by norm_num))

omit [Finite S] in
theorem small [Nontrivial S] (h : log (Nat.card S:ℝ) ≤ 10^5) : ManySeparated S := by
  obtain ⟨z,hz⟩ := exists_ne (1:S)
  refine ⟨zpowers z,inferInstance,z,{1},mem_zpowers z,hz,singleton_nonempty _,?_,?_⟩
  · intro x hx y hy hne
    exact (hne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  rw [card_singleton,Nat.cast_one,mul_one]
  nlinarith only [h,half_le_log_two,sq_nonneg (log 2 - 1/2)]

end LogRank.Separation

namespace LogRank

theorem separation_two_thirds {G : Type} [Group G] [Fintype G]
    (h : OnFactors G SeparationAlternative) (f : G → Bool) :
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ Real.exp (10^23 * Real.log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ)) := by
  apply quadratic_factor_two_thirds G _ f
  intro H hh S _ _ hn p hp
  have : Finite S := Finite.of_surjective p hp
  exact (h H hh S hn p hp).imp_right Separation.quadratic

theorem finite_group_of_separation (h : SimpleSeparation) : FiniteGroupTwoThirds := by
  refine ⟨10^23,by norm_num,?_⟩
  intro G _ _ f
  apply separation_two_thirds _ f
  intro H _ S _ _ hn p hp
  have : Finite S := Finite.of_surjective p hp
  exact h S hn

end LogRank
