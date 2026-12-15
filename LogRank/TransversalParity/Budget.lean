module

public import LogRank.TransversalParity.Spec
public import LogRank.TransversalEnergy.Parity

/-!
# Parseval cost of every odd cone
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Energy
variable {S V : Finset X} {b : Finset X → ℤ} {d : ℕ}

lemma BitPolynomial.normalized (h : BitPolynomial S b d) : Normalized S (fun _ => 0) d b := by
  refine ⟨h.2,fun _ _ _ he => (he rfl).elim,fun _ hc => bool_square ?_ hc⟩
  intro Z hz
  unfold value
  rw [← Int.cast_sum]
  rcases h.1 Z hz with he|he <;> simp [he]

/-- Modulo 2, terms of smaller degree disappear from every scaled
Walsh coefficient. -/
lemma BitPolynomial.parity (h : BitPolynomial S b d) (V : Finset X) :
    (2 : ℤ) ∣ scaled S b d V - (extensions (oddTerms S b d) V : ℤ) := by
  let E := oddTerms S b d
  have he : (extensions E V:ℤ) =
      ∑ U ∈ S.powerset, if V ⊆ U then (if U ∈ E then 1 else 0) else 0 := by
    rw [← sum_filter,← sum_filter]
    have hh : (cone S V).filter (· ∈ E) = E.filter (fun U => V ⊆ U) := by
      ext U
      simp only [cone,mem_filter,mem_powerset]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h =>
        ⟨⟨(mem_powersetCard.mp (mem_filter.mp h.1).1).1,h.2⟩,h.1⟩⟩
    unfold cone at hh
    rw [hh,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he,scaled,← sum_sub_distrib]
  refine dvd_sum fun U hU => ?_
  by_cases hV : V ⊆ U
  swap
  · simp [hV]
  rw [ite_eq_left hV,ite_eq_left hV]
  have hs := mem_powerset.mp hU
  by_cases hd : U.card = d
  · simp only [hd,Nat.sub_self,pow_zero,one_mul,E,oddTerms,mem_filter,mem_powersetCard,
      hs,true_and]
    split <;> omega
  have hn : U ∉ E := fun h => hd (mem_powersetCard.mp (mem_filter.mp h).1).2
  rw [ite_eq_right hn,sub_zero]
  by_cases hz : b U = 0
  · simp [hz]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by have := h.2 U hs hz; omega)) _

theorem parity_bound : ParityBound := by
  intro X S b d hd h E M H
  let F := M \ E
  let a := scaled S b d
  have hh (U) (hu : U ∈ H) : (1:ℤ) ≤ a U ^ 2 := by
    have he := Nat.odd_iff.mp (mem_filter.mp hu).2.2
    have ha : a U ≠ 0 := by
      have hp : (2:ℤ) ∣ a U - (extensions E U:ℤ) := h.parity U
      omega
    have := sq_pos_of_ne_zero ha
    omega
  have hv (U) (hu : U ∈ F) :
      U ∈ S.powerset ∧ U.Nonempty ∧ ¬ Odd (extensions E U) ∧ (4:ℤ) ≤ a U ^ 2 := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hu
    obtain ⟨hc,hz⟩ := mem_filter.mp hm
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hc
    have hp : 2 ∣ b U := by_contra (fun h => hn (mem_filter.mpr ⟨hc,h⟩))
    have he' : a U = b U := h.normalized.high hs he
    have hp' : 2 ∣ a U := he'.symm ▸ hp
    have hpar : (2:ℤ) ∣ a U - (extensions E U:ℤ) := h.parity U
    refine ⟨mem_powerset.mpr hs, card_pos.mp (by omega),?_,?_⟩
    · intro ho
      have := Nat.odd_iff.mp ho
      omega
    · rcases (show a U ≤ -2 ∨ 2 ≤ a U by omega) with he|he <;> nlinarith
  have hD : Disjoint H F := disjoint_left.mpr fun _ hu hf =>
    (hv _ hf).2.2.1 (mem_filter.mp hu).2.2
  have hU : H ∪ F ⊆ S.powerset.filter Finset.Nonempty := by
    intro U hU
    apply mem_filter.mpr
    rcases mem_union.mp hU with hU|hU
    · exact ⟨(mem_filter.mp hU).1,(mem_filter.mp hU).2.1⟩
    exact ⟨(hv _ hU).1,(hv _ hU).2.1⟩
  apply Nat.cast_le (α := ℤ) |>.mp
  change ↑(H.card + 4*F.card) ≤ (↑(4^(d-1):ℕ):ℤ)
  push_cast
  calc
    _ = (∑ _ ∈ H, (1:ℤ)) + (∑ _ ∈ F, (4:ℤ)) := by simp [mul_comm]
    _ ≤ (∑ U ∈ H, a U^2) + (∑ U ∈ F, a U^2) :=
      add_le_add (sum_le_sum hh) (sum_le_sum fun U hU => (hv U hU).2.2.2)
    _ = ∑ U ∈ H ∪ F, a U^2 := (sum_union hD).symm
    _ ≤ ∑ U ∈ S.powerset with U.Nonempty, a U^2 :=
      sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := h.normalized.budget hd

#print axioms parity_bound

end LogRank.Transversal
