module

public import LogRank.TransversalExtra.Faces
public import LogRank.TransversalParity.Charge

/-!
# Incidence costs on a fixed pair of layers
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Adjacent
open Triple
variable {m d j : ℕ} [Fintype I] {a : I → Fin 3 → X}

/-- Charge only nonempty lower-degree subsets of the indicated codimension. -/
def bill (S : Finset X) (A : Finset X → ℤ) (d m : ℕ) : ℤ :=
  ∑ U ∈ lower S d with d-U.card = m, A U ^ 2

lemma bill_nonneg (S : Finset X) (A : Finset X → ℤ) (d m : ℕ) :
    0 ≤ bill S A d m := sum_nonneg fun _ _ => sq_nonneg _

lemma bill_le (S : Finset X) (A : Finset X → ℤ) (d : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, bill S A d m ≤ mass S d A :=
  sum_fiberwise_le_sum_of_sum_fiber_nonneg
    (g := fun U : Finset X => d-U.card) fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma billed (a : I → Fin 3 → X) (A : Finset X → ℤ)
    (hm : m < Fintype.card I) (hj : j < m) :
    (∑ V ∈ faces a m, up (ground a) (fun U => (A U)^2) j V) ≤
      ((Fintype.card I-m+j).choose j:ℤ) * bill (ground a) A (Fintype.card I) (m-j) := by
  let S := ground a
  let d := Fintype.card I
  let T := (lower S d).filter fun U => d-U.card = m-j
  have he (V) (hv : V ∈ faces a m) :
      up S (fun U => (A U)^2) j V = ∑ U ∈ T, if U ∈ layer S j V then (A U)^2 else 0 := by
    have hf := (mem_filter.mp hv).2
    rw [← sum_filter]
    have hs : layer S j V ⊆ T := by
      intro U hu
      obtain ⟨hs,_,he⟩ := mem_layer.mp hu
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hs,
        card_pos.mp (by omega),by unfold d; omega⟩,by unfold d; omega⟩
    rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
    rfl
  rw [sum_congr rfl he,sum_comm,bill,mul_sum]
  refine sum_le_sum fun U hu => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  obtain ⟨hu,hc⟩ := mem_filter.mp hu
  have ht := (mem_filter.mp hu).2.2
  have hU : U.card = Fintype.card I - m + j := by omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((down_degree _ _ _ _).trans_eq (by rw [hU]))) (sq_nonneg _)

lemma face_in_core {V : Finset X} {s : ℕ} (hv : V ∈ faces a m)
    (hm : m < Fintype.card I) (hs : s < m) :
    V ∈ core a s := by
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,card_pos.mp (by omega),by omega⟩

end Adjacent

end LogRank.Transversal
