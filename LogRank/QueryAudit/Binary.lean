module
public import LogRank.QueryAudit.Minimum
public import LogRank.QueryAudit.Walsh

/-! Equality of parity depth and the optimal weighted character cost on a binary cube. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate

variable {n : ℕ}

lemma binary_cost (q : AddChar (Cube n) ℂ) : Nat.clog 2 (addOrderOf q) ≤ 1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_one]
  apply Nat.le_of_dvd (by decide)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,two_smul]
  ext x : 1
  rw [AddChar.add_apply,← AddChar.map_add_eq_mul,cube_double,AddChar.zero_apply,
    AddChar.map_zero_eq_one]

lemma read_bit (S : Finset (Fin n)) (x : Cube n) :
    (if χ S x = 1 then (0:ZMod 2) else 1) = parity S x := by
  rcases bit (parity S x) with h|h <;> norm_num [χ,h]

theorem char_of_parity {f : Cube n → Bool} {k : ℕ} (h : ParityTree f k) :
    CharacterTree f k := by
  induction h with
  | leaf b m => exact .leaf b m
  | ask q F m _ ih =>
    have ht := CharacterTree.ask (χ (mask q))
      (fun z => F (if z = 1 then 0 else 1)) m (fun _ => ih _)
    simp only [read_bit,parity_mask] at ht
    exact ht.mono (Nat.add_le_add_left (binary_cost _) m)

theorem same_depth (f : Cube n → Bool) : charCost f = parityDepth f :=
  le_antisymm (char_optimal.mp (char_of_parity (parity_at_min f)))
    (parity_optimal.mp ((char_at_min f).toParityTree (cube_double n)))

end LogRank.QueryAudit
