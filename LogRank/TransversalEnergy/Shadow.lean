module

public import LogRank.TransversalEnergy.Parity

/-!
# A weighted incidence bound for every family of maximal terms
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Energy

variable {S : Finset X} {E H : Finset (Finset X)} {c : Finset X → ℝ}
  {b : Finset X → ℤ} {d k r : ℕ}

def hits (H : Finset (Finset X)) (U : Finset X) := (H.filter fun V => V ⊆ U).card

lemma accumulate (E : Finset (Finset X)) (S : Finset X) (a : Finset X → ℤ)
    (hn : ∀ V ∈ H, V.Nonempty) :
    (∑ V ∈ H, ∑ U ∈ cone S V, cost E a U) =
      ∑ U ∈ S.powerset with U.Nonempty, (hits H U:ℤ) * cost E a U := by
  simp only [cone,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro U _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  split
  · rfl
  rename_i he
  have hz : (H.filter fun V => V ⊆ U) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro V hV
    obtain ⟨hV,hv⟩ := mem_filter.mp hV
    exact he ((hn V hV).mono hv)
  rw [hz,card_empty,Nat.cast_zero,zero_mul]

lemma Normalized.cost_upper (h : Normalized S c d b) (hh : H ⊆ S.powersetCard k)
    (hb : ∀ U ⊆ S, U.card ≤ d → U ∉ E → hits H U ≤ r)
    (U : Finset X) (hs : U ⊆ S) :
    (hits H U:ℤ) * cost E (scaled S b d) U ≤
      (max (d.choose k) (3*r) : ℕ) * (scaled S b d U)^2 := by
  by_cases hd : U.card ≤ d
  swap
  · simp [cost,h.truncate (lt_of_not_ge hd)]
  unfold cost
  split
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Nat.cast_le.mpr
    refine le_trans ?_ (le_max_left ..)
    have he : (H.filter fun V => V ⊆ U) ⊆ U.powersetCard k := by
      intro V hV
      obtain ⟨hV,hv⟩ := mem_filter.mp hV
      exact mem_powersetCard.mpr ⟨hv,(mem_powersetCard.mp (hh hV)).2⟩
    exact (card_le_card he).trans ((card_powersetCard ..).le.trans (Nat.choose_le_choose _ hd))
  rename_i hn
  rw [← mul_assoc, mul_comm _ (3:ℤ)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (Nat.mul_le_mul_left 3 (hb U hs hd hn)).trans (le_max_right (d.choose k) (3*r))

theorem Normalized.bound (h : Normalized S c d b) (hk : 0 < k) (hd : k < d)
    (he : E ⊆ maximal c S d) (hh : H ⊆ S.powersetCard k)
    (hb : ∀ U ⊆ S, U.card ≤ d → U ∉ E → hits H U ≤ r) :
    (∑ V ∈ H, (extensions E V + 3 * (extensions E V % 2))) ≤
        max (d.choose k) (3*r) * 4^(d-1) := by
  have hcard (V : Finset X) (hV : V ∈ H) := (mem_powersetCard.mp (hh hV)).2
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ ∑ V ∈ H, ∑ U ∈ cone S V, cost E (scaled S b d) U := by
      exact sum_le_sum fun V hV => h.cost_lower he V ((hcard V hV).trans_lt hd)
    _ = _ := accumulate E S _ fun V hV => card_pos.mp ((hcard V hV).symm ▸ hk)
    _ ≤ (max (d.choose k) (3*r) : ℕ) * ∑ U ∈ S.powerset with U.Nonempty, scaled S b d U ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun U hU => h.cost_upper hh hb U (mem_powerset.mp (mem_filter.mp hU).1)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.budget (by omega)) (Nat.cast_nonneg _)

end Energy

theorem maximal_bound : MaximalBound := by
  intro X S c lo hi d hd hv hc
  obtain ⟨b,h⟩ := Energy.normalize hv hc
  have hu : maximal c S d ⊆ S.powerset.filter Finset.Nonempty := by
    intro U hU
    obtain ⟨hs,he⟩ := mem_powersetCard.mp (mem_filter.mp hU).1
    exact mem_filter.mpr ⟨mem_powerset.mpr hs,card_pos.mp (by omega)⟩
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ = ∑ _U ∈ maximal c S d, (1:ℤ) := by simp
    _ ≤ ∑ U ∈ maximal c S d, Energy.scaled S b d U ^ 2 :=
      sum_le_sum fun U hU => by have := sq_pos_of_ne_zero (h.nonzero hd hU); omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := h.budget hd

theorem shadow_bound : ShadowBound := by
  intro X S c lo hi d k r hk hd hv hc E he H hh hb
  obtain ⟨b,h⟩ := Energy.normalize hv hc
  exact h.bound hk hd he hh hb

#print axioms maximal_bound
#print axioms shadow_bound

end LogRank.Transversal
