module
public import LogRank.PPTEquality.Packing

/-! Greedy construction of a finite code with small pairwise agreement. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def Good (v : X → I → symbol t) (S : Finset X) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t * agree (v x) (v y) ≤ 2 * Fintype.card I

variable {t : ℕ}

lemma good_code (t : ℕ) (hX : Fintype.card X ≤ 2 ^ Fintype.card I) (S : Finset X) :
    ∃ v : X → I → symbol t, Good v S := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨w⟩ := symbol_positive t
    exact ⟨fun _ _ => w,by simp [Good]⟩
  | @insert a S ha ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := packing hX S v
    let u := Function.update v a w
    have hua : u a = w := Function.update_self _ _ _
    have hu (i : X) (hi : i ∈ S) : u i = v i :=
      Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
    refine ⟨u,fun i hi j hj hij => ?_⟩
    rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
    · exact (hij (hi.trans hj.symm)).elim
    · rw [hi,hua,hu _ hj,agree_comm]
      exact hw _ hj
    · rw [hj,hua,hu _ hi]
      exact hw _ hi
    · rw [hu _ hi,hu _ hj]
      exact hv _ hi _ hj hij

abbrev square (m : ℕ) := Fin m × Fin m

def side (n : ℕ) := n.sqrt + 1

lemma side_pos (n : ℕ) : 0 < side n := Nat.succ_pos _

lemma square_le (n : ℕ) : n ≤ Fintype.card (square (side n)) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.lt_succ_sqrt n).le

lemma side_le {n : ℕ} (hn : 1 ≤ n) : (side n:ℝ) ≤ 2 * √(n:ℝ) := by
  have hs : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  rw [side,Nat.cast_add,Nat.cast_one]
  linarith only [nat_sqrt_le_real_sqrt (a := n),hs]

lemma square_code (n t : ℕ) :
    ∃ v : bits n → square (side n) → symbol t, Good v univ := by
  apply good_code
  rw [bits_card]
  exact Nat.pow_le_pow_right (by norm_num) (square_le n)

end LogRank.PPT.EqComm
