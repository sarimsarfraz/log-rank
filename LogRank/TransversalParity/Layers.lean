module

public import LogRank.TransversalParity.Nine

/-!
# Walsh coefficients on consecutive layers of the inclusion lattice
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Adjacent
open Energy

variable {S T V : Finset X} {j d : ℕ}

/-- The j-th upper layer of the inclusion lattice above V inside S. -/
def layer (S : Finset X) (j : ℕ) (V : Finset X) :=
  (cone S V).filter fun U => U.card = V.card+j

def up (S : Finset X) (f : Finset X → ℤ) (j : ℕ) (V : Finset X) :=
  ∑ U ∈ layer S j V, f U

lemma mem_layer {U : Finset X} :
    U ∈ layer S j V ↔ U ⊆ S ∧ V ⊆ U ∧ U.card = V.card+j := by
  simp only [layer,cone,mem_filter,mem_powerset,and_assoc]

lemma layer_card (h : V ⊆ S) :
    (layer S j V).card = (S.card - V.card).choose j := by
  rw [← card_sdiff_of_subset h,← card_powersetCard]
  refine card_bij (fun U _ => U \ V) ?_ ?_ ?_
  · intro U hu
    obtain ⟨hs,hv,he⟩ := mem_layer.mp hu
    exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
      ⟨hs (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,by rw [card_sdiff_of_subset hv]; omega⟩
  · intro U hu W hw he
    have h₁ := union_sdiff_of_subset (mem_layer.mp hu).2.1
    have h₂ := union_sdiff_of_subset (mem_layer.mp hw).2.1
    exact h₁.symm.trans (by rw [he,h₂])
  intro U hu
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hu
  have hh : Disjoint V U := disjoint_left.mpr fun _ hv hu => (mem_sdiff.mp (hs hu)).2 hv
  refine ⟨V ∪ U,mem_layer.mpr ⟨union_subset h (hs.trans sdiff_subset),subset_union_left,
    by rw [card_union_of_disjoint hh,he]⟩,?_⟩
  ext x
  simp only [mem_sdiff,mem_union]
  have hx (hu : x ∈ U) := (mem_sdiff.mp (hs hu)).2
  tauto

/-- A bit coefficient at T appears once for each intermediate set
of the chosen size between V and T. -/
theorem up_eq (S V : Finset X) (b : Finset X → ℤ) (d j : ℕ) :
    up S (scaled S b d) j V = ∑ T ∈ cone S V,
      ((T.card-V.card).choose j : ℤ) * (2^(d-T.card)*b T) := by
  unfold up scaled
  rw [sum_comm,cone,sum_filter]
  apply sum_congr rfl
  intro T ht
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : (layer S j V).filter (fun U => U ⊆ T) = layer T j V := by
    ext U
    simp only [mem_filter,mem_layer]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (mem_powerset.mp ht),h.2⟩,h.1⟩⟩
  rw [he]
  split
  · rename_i h
    rw [layer_card h]
  rename_i h
  have hn : layer T j V = ∅ := eq_empty_iff_forall_notMem.mpr
    fun U hu => h ((mem_layer.mp hu).2.1.trans (mem_layer.mp hu).1)
  simp [hn]

def lower (S : Finset X) (d : ℕ) :=
  S.powerset.filter fun U => U.Nonempty ∧ U.card < d

def mass (S : Finset X) (d : ℕ) (a : Finset X → ℤ) :=
  ∑ U ∈ lower S d, (a U)^2

lemma down_degree (H : Finset (Finset X)) (j : ℕ) (U : Finset X) (S : Finset X) :
    (H.filter fun V => U ∈ layer S j V).card ≤ U.card.choose j := by
  by_cases hj : j ≤ U.card
  · rw [← Nat.choose_symm hj,← card_powersetCard]
    apply card_le_card
    intro V hv
    obtain ⟨_,hu,he⟩ := mem_layer.mp (mem_filter.mp hv).2
    exact mem_powersetCard.mpr ⟨hu,by omega⟩
  rw [show (H.filter fun V => U ∈ layer S j V) = ∅ from
    eq_empty_iff_forall_notMem.mpr (fun _ hv => by
      have := (mem_layer.mp (mem_filter.mp hv).2).2.2
      omega),card_empty]
  exact Nat.zero_le _

theorem up_mass (S : Finset X) (a : Finset X → ℤ) {H : Finset (Finset X)}
    (h : ∀ V ∈ H, V.Nonempty ∧ V.card+j < d) :
    ∑ V ∈ H, up S (fun U => (a U)^2) j V ≤
      ((d-1).choose j:ℤ) * mass S d a := by
  have he (V) (hv : V ∈ H) :
      up S (fun U => (a U)^2) j V = ∑ U ∈ lower S d, if U ∈ layer S j V then (a U)^2 else 0 := by
    rw [← sum_filter]
    have hs : layer S j V ⊆ lower S d := by
      intro U hu
      obtain ⟨hs,hv',he⟩ := mem_layer.mp hu
      exact mem_filter.mpr ⟨mem_powerset.mpr hs,(h _ hv).1.mono hv',he.trans_lt (h _ hv).2⟩
    rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
    rfl
  rw [sum_congr rfl he,sum_comm,mass,mul_sum]
  refine sum_le_sum fun U hu => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hU := (mem_filter.mp hu).2.2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((down_degree H j U S).trans (Nat.choose_le_choose _ (by omega)))) (sq_nonneg _)

#print axioms up_eq
#print axioms up_mass

end Adjacent

end LogRank.Transversal
