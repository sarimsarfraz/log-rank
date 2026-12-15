module

public import LogRank.TransversalEnergy.Integral

/-!
# Integral Parseval identity on a finite Boolean subcube
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Energy

variable {S C : Finset X} {c : Finset X → ℝ} {b : Finset X → ℤ} {d : ℕ}

/-- Walsh coefficients in the characters 2x−1, multiplied by 2^d. -/
def scaled (S : Finset X) (b : Finset X → ℤ) (d : ℕ) (U : Finset X) : ℤ :=
  ∑ A ∈ S.powerset, if U ⊆ A then 2^(d-A.card)*b A else 0

lemma Normalized.truncate (h : Normalized S c d b) {U : Finset X} (hu : d < U.card) :
    scaled S b d U = 0 := by
  unfold scaled
  refine sum_eq_zero fun A hA => ?_
  split
  · rename_i he
    have hn : b A = 0 := by
      by_contra hn
      exact hu.not_ge ((card_le_card he).trans (h.level A (mem_powerset.mp hA) hn))
    rw [hn,mul_zero]
  rfl

lemma Normalized.high (h : Normalized S c d b) (hc : C ⊆ S) (hd : C.card = d) :
    scaled S b d C = b C := by
  unfold scaled
  rw [sum_eq_single_of_mem C (mem_powerset.mpr hc)]
  · simp [hd]
  intro A hA hn
  split
  · rename_i he
    have hz : b A = 0 := by
      by_contra hh
      exact hn (eq_of_subset_of_card_le he ((h.level A (mem_powerset.mp hA) hh).trans_eq hd.symm)).symm
    rw [hz,mul_zero]
  rfl

lemma Normalized.pair (h : Normalized S c d b) (p : Finset X × Finset X) (hp : p ∈ pairs S) :
    (∑ U ∈ S.powerset,
      (if U ⊆ p.1 then 2^(d-p.1.card)*b p.1 else 0) *
      (if U ⊆ p.2 then 2^(d-p.2.card)*b p.2 else 0)) =
    2^(2*d-(p.1 ∪ p.2).card) * (b p.1 * b p.2) := by
  obtain ⟨A,B⟩ := p
  obtain ⟨hA,hB⟩ := mem_product.mp hp
  dsimp only at hA hB ⊢
  have ha := mem_powerset.mp hA
  have hb := mem_powerset.mp hB
  let q := (2:ℤ)^(d-A.card)*b A * (2^(d-B.card)*b B)
  have he : (S.powerset.filter fun U => U ⊆ A ∩ B) = (A ∩ B).powerset := by
    ext U
    exact mem_filter.trans (and_iff_right_of_imp (fun h => mem_powerset.mpr
      (h.trans (inter_subset_left.trans ha))) |>.trans mem_powerset.symm)
  calc
    _ = ∑ U ∈ S.powerset, if U ⊆ A ∩ B then q else 0 := by
      refine sum_congr rfl fun U _ => ?_
      by_cases hU : U ⊆ A <;> by_cases hV : U ⊆ B <;> simp [q,subset_inter_iff,hU,hV]
    _ = 2^(A ∩ B).card * q := by
      rw [← sum_filter,he,sum_const,card_powerset,nsmul_eq_mul]
      simp
    _ = _ := by
      by_cases h₁ : b A = 0
      · simp [q,h₁]
      by_cases h₂ : b B = 0
      · simp [q,h₂]
      have h₃ := h.level A ha h₁
      have h₄ := h.level B hb h₂
      have he' : 2*d-(A ∪ B).card = (A ∩ B).card + ((d-A.card) + (d-B.card)) := by
        have := card_union_add_card_inter A B
        omega
      unfold q
      rw [he',pow_add,pow_add]
      ring

/-- Parseval in integral normalization, derived by expanding the two
copies of the polynomial and grouping by the union of their supports. -/
theorem Normalized.energy (h : Normalized S c d b) :
    ∑ U ∈ S.powerset, scaled S b d U ^ 2 = 2^d * scaled S b d ∅ := by
  let F (p : Finset X × Finset X) := 2^(2*d-(p.1 ∪ p.2).card) * (b p.1 * b p.2)
  have hmap (p : Finset X × Finset X) (hp : p ∈ pairs S) : p.1 ∪ p.2 ∈ S.powerset := by
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset (mem_powerset.mp ha) (mem_powerset.mp hb))
  let q (U A : Finset X) := if U ⊆ A then 2^(d-A.card)*b A else 0
  calc
    _ = ∑ U ∈ S.powerset, ∑ p ∈ pairs S, q U p.1 * q U p.2 := by
      refine sum_congr rfl ?_
      intro U _
      rw [scaled,sq,sum_mul_sum,pairs,sum_product]
    _ = ∑ p ∈ pairs S, F p := by
      rw [sum_comm]
      exact sum_congr rfl h.pair
    _ = ∑ C ∈ S.powerset, 2^(2*d-C.card) * b C := by
      rw [← sum_fiberwise_of_maps_to (g := fun p => p.1 ∪ p.2) hmap F]
      refine sum_congr rfl ?_
      intro C hC
      have hu := h.square C (mem_powerset.mp hC)
      rw [← hu,mul_sum]
      refine sum_congr rfl fun p hp => ?_
      unfold F
      rw [(mem_filter.mp hp).2]
    _ = _ := by
      rw [scaled,mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [ite_eq_left (empty_subset A),← mul_assoc,← pow_add]
      by_cases hn : b A = 0
      · simp [hn]
      have := h.level A (mem_powerset.mp hA) hn
      rw [show 2*d-A.card = d+(d-A.card) by omega]

theorem Normalized.budget (h : Normalized S c d b) (hd : 1 ≤ d) :
    (∑ U ∈ S.powerset with U.Nonempty, scaled S b d U ^ 2) ≤ (4:ℤ)^(d-1) := by
  have he : S.powerset.filter (fun U => ¬ U.Nonempty) = {∅} := by
    ext U
    simp
    rintro rfl
    exact empty_subset _
  have he' := sum_filter_add_sum_filter_not S.powerset Finset.Nonempty
    (fun U => scaled S b d U ^ 2)
  rw [h.energy,he,sum_singleton] at he'
  rw [show (4:ℤ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
  rw [show (2:ℤ)^d = 2^(d-1)*2 by rw [← pow_succ, Nat.sub_add_cancel hd]] at he'
  nlinarith only [he',sq_nonneg (scaled S b d ∅ - 2^(d-1))]

#print axioms Normalized.budget

end Energy

end LogRank.Transversal
