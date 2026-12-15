module

public import LogRank.TransversalEnergy.Parseval

/-!
# Parity and the three-unit penalty for odd extension counts
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Energy

variable {S V : Finset X} {E : Finset (Finset X)} {c : Finset X → ℝ}
  {b : Finset X → ℤ} {d : ℕ}

def cone (S V : Finset X) := S.powerset.filter fun U => V ⊆ U

lemma cone_card (h : V ⊆ S) : (cone S V).card = 2^(S.card - V.card) := by
  have he : cone S V = (S \ V).powerset.image (V ∪ ·) := by
    ext U
    constructor
    · intro hu
      obtain ⟨hu,hv⟩ := mem_filter.mp hu
      refine mem_image.mpr ⟨U \ V,mem_powerset.mpr ?_,union_sdiff_of_subset hv⟩
      exact fun _ hi => mem_sdiff.mpr ⟨mem_powerset.mp hu (mem_sdiff.mp hi).1,
        (mem_sdiff.mp hi).2⟩
    intro hu
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset h ((mem_powerset.mp hA).trans sdiff_subset)),subset_union_left⟩
  have hi : Set.InjOn (V ∪ ·) (↑(S \ V).powerset : Set (Finset X)) := by
    have inv (U) (hu : U ∈ (S \ V).powerset) : (V ∪ U) \ V = U := by
      ext i
      have h' (hi : i ∈ U) := (mem_sdiff.mp (mem_powerset.mp hu hi)).2
      simp only [mem_sdiff,mem_union]
      tauto
    intro U hu W hw he
    exact (inv U hu).symm.trans ((congrArg (· \ V) he).trans (inv W hw))
  rw [he,card_image_of_injOn hi,card_powerset,card_sdiff_of_subset h]

/-- Summing Walsh coefficients over a cone gains one factor of two for
each free degree. This holds even for arbitrary integer coefficients. -/
theorem divisible (S V : Finset X) (b : Finset X → ℤ) (d : ℕ) :
    (2:ℤ)^(d - V.card) ∣ ∑ U ∈ cone S V, scaled S b d U := by
  unfold scaled
  rw [sum_comm]
  refine dvd_sum fun A hA => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : (cone S V).filter (fun U => U ⊆ A) = cone A V := by
    ext U
    simp only [cone,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (mem_powerset.mp hA),h.2⟩,h.1⟩⟩
  rw [he]
  by_cases hv : V ⊆ A
  · rw [cone_card hv,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hem : cone A V = ∅ := eq_empty_iff_forall_notMem.mpr fun U h => by
    obtain ⟨hu,hs⟩ := mem_filter.mp h
    exact hv (hs.trans (mem_powerset.mp hu))
  rw [hem,card_empty,Nat.cast_zero,zero_mul]
  exact dvd_zero _

def cost (E : Finset (Finset X)) (a : Finset X → ℤ) (U : Finset X) : ℤ :=
  if U ∈ E then (a U)^2 else 3 * (a U)^2

lemma cost_even (E : Finset (Finset X)) (S V : Finset X) (b : Finset X → ℤ)
    (hd : V.card < d) :
    (2:ℤ) ∣ ∑ U ∈ cone S V, cost E (scaled S b d) U := by
  have he : (2:ℤ) ∣ ∑ U ∈ cone S V, scaled S b d U :=
    (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hd)).trans (divisible ..)
  apply (dvd_add_left he).mp
  rw [← sum_add_distrib]
  refine dvd_sum fun U _ => ?_
  set z := scaled S b d U
  have hz : (2:ℤ) ∣ z^2 + z := by
    rw [show z^2+z = z*(z+1) by ring]
    exact Int.two_dvd_mul_add_one z
  unfold cost
  split
  · exact hz
  rw [show 3*z^2 + z = (z^2 + z) + 2*z^2 by ring]
  exact dvd_add hz (dvd_mul_right _ _)

lemma square_slack {z : ℤ} (hz : z ≠ 0) : z^2 - 1 = 0 ∨ 3 ≤ z^2 - 1 := by
  rcases (show z ≤ -2 ∨ z = -1 ∨ z = 1 ∨ 2 ≤ z by omega) with h|h|h|h
  · exact Or.inr (by nlinarith)
  · rw [h]; norm_num
  · rw [h]; norm_num
  exact Or.inr (by nlinarith)

lemma sum_slack {A : Type} (s : Finset A) (f : A → ℤ)
    (h : ∀ x ∈ s, f x = 0 ∨ 3 ≤ f x) :
    (∑ x ∈ s, f x) = 0 ∨ 3 ≤ ∑ x ∈ s, f x := by
  by_cases h₀ : (∑ x ∈ s, f x) = 0
  · exact Or.inl h₀
  obtain ⟨x,hx,hx'⟩ := exists_ne_zero_of_sum_ne_zero h₀
  apply Or.inr
  exact ((h x hx).resolve_left hx').trans
    (single_le_sum (f := f) (fun y hy => by have := h y hy; omega) hx)

lemma Normalized.nonzero (h : Normalized S c d b) (hd : 1 ≤ d) {U : Finset X}
    (hu : U ∈ maximal c S d) : scaled S b d U ≠ 0 := by
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp hu
  rw [h.high hs hk]
  exact h.nz U hs (card_pos.mp (by omega)) hn

/-- An odd number of required nonzero entries costs at least three
extra units. Either one of their magnitudes is at least two, or an
additional coefficient outside the family must be nonzero. -/
theorem Normalized.cost_lower (h : Normalized S c d b) (he : E ⊆ maximal c S d)
    (V : Finset X) (hv : V.card < d) :
    ((extensions E V + 3 * (extensions E V % 2) : ℕ) : ℤ) ≤
      ∑ U ∈ cone S V, cost E (scaled S b d) U := by
  have hs := sum_slack (cone S V)
    (fun U => cost E (scaled S b d) U - if U ∈ E then 1 else 0) (by
      intro U _
      unfold cost
      split
      · rename_i hU
        exact square_slack (h.nonzero (by omega) (he hU))
      have hn := sq_nonneg (scaled S b d U)
      omega)
  have hc : (cone S V).filter (· ∈ E) = E.filter (fun U => V ⊆ U) := by
    ext U
    simp only [cone,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h =>
      ⟨⟨(mem_powersetCard.mp (mem_filter.mp (he h.1)).1).1,h.2⟩,h.1⟩⟩
  rw [sum_sub_distrib,← sum_filter,hc,sum_const,nsmul_eq_mul,mul_one] at hs
  have hh := cost_even E S V b hv
  unfold extensions
  omega

#print axioms Normalized.cost_lower

end Energy

end LogRank.Transversal
