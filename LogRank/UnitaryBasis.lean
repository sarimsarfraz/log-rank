module

public import LogRank.UnitaryBasis.Regular

/-! Existence of a complete unitary character table on every finite group. -/
@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate Classical
open Finset
namespace LogRank.GroupEntropy

theorem table_exists (G : Type) [Group G] [Fintype G] :
    ∃ n : ℕ, Nonempty (Table G (Fin n)) := by
  obtain ⟨I, _, f, hf, hr⟩ := (regular G).split_all
  let S := univ.image f
  let e := (Fintype.equivFin S).symm
  let χ (i : Fin (Fintype.card S)) : G → ℂ := (e i).val
  have hc (i) : SimpleChar (χ i) := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (e i).property
    unfold χ
    rw [← hj]
    exact hf j
  unfold SimpleChar at hc
  choose d hd U hU hχ using hc
  refine ⟨Fintype.card S, ⟨⟨d, hd, U, ?_, ?_⟩⟩⟩
  · intro i j
    have hχ' (k) : SimpleChar (χ k) := ⟨_,hd k,U k,hU k,hχ k⟩
    have hinj : Function.Injective χ :=
      fun _ _ he => e.injective (Subtype.ext he)
    rw [← hχ, ← hχ, (hχ' i).orth (hχ' j)]
    by_cases h : i = j
    · subst j; simp
    · rw [ite_eq_right (show χ i ≠ χ j from fun hh => h (hinj hh)), ite_eq_right h]
  · apply Nat.cast_injective (R := ℂ)
    push_cast
    calc
      _ = ∑ i, (χ i 1)^2 := by simp_rw [hχ, URep.chi_one, Fintype.card_fin]
      _ = ∑ x : S, x.val 1 ^ 2 := Equiv.sum_comp e (fun x => x.val 1 ^ 2)
      _ = ∑ x ∈ S, x 1 ^ 2 := (sum_subtype S (fun _ => Iff.rfl) (fun x => x 1 ^ 2)).symm
      _ = _ := degree_sum hf hr

/-- A choice of table can be made separately on each restricted group. -/
def tableSize (G : Type) [Group G] [Fintype G] : ℕ := (table_exists G).choose

def unitaryTable (G : Type) [Group G] [Fintype G] : Table G (Fin (tableSize G)) :=
  Classical.choice (table_exists G).choose_spec

end LogRank.GroupEntropy
