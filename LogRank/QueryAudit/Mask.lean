module
public import LogRank.QueryAudit.Tree

/-! Every additive map on the cube is a coordinate subset sum, and conversely. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate

variable {n : ℕ}

def parity (S : Finset (Fin n)) : Cube n →+ ZMod 2 where
  toFun x := ∑ i ∈ S, x i
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

def unit (i : Fin n) : Cube n := Pi.single i 1

lemma parity_unit (S : Finset (Fin n)) (i : Fin n) :
    parity S (unit i) = if i ∈ S then 1 else 0 := by
  simp [parity,unit,Pi.single_apply]

lemma bit (b : ZMod 2) : b = 0 ∨ b = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b

lemma decompose (x : Cube n) : (∑ i, Pi.single i (x i) : Cube n) = x := by
  funext j
  simp [Pi.single_apply]

def mask (q : Cube n →+ ZMod 2) : Finset (Fin n) :=
  univ.filter fun i => q (unit i) = 1

theorem parity_mask (q : Cube n →+ ZMod 2) : parity (mask q) = q := by
  apply AddMonoidHom.ext
  intro x
  change ∑ i ∈ mask q, x i = q x
  rw [mask,sum_filter,← congrArg q (decompose x),map_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases bit (x i) with h|h
  · simp [h]
  · change (if q (unit i) = 1 then x i else 0) = q (Pi.single i (x i))
    rw [h]
    change (if q (unit i) = 1 then 1 else 0) = q (unit i)
    rcases bit (q (unit i)) with e|e <;> simp [e]

abbrev MaskTree (n : ℕ) := Tree (Finset (Fin n)) (fun _ => ZMod 2)

def readMask (S : Finset (Fin n)) (x : Cube n) : ZMod 2 := ∑ i ∈ S, x i

theorem parity_iff (f : Cube n → Bool) (k : ℕ) :
    ParityTree f k ↔ ∃ t : MaskTree n, t.run readMask = f ∧
      ∀ x, t.bits readMask (fun _ => 1) x ≤ k := by
  constructor
  · intro h
    induction h with
    | leaf b m => exact ⟨.leaf b,rfl,fun _ => Nat.zero_le _⟩
    | ask q F m _ ih =>
      choose t he hc using ih
      refine ⟨.ask (mask q) t,?_,?_⟩
      · funext x
        rw [Tree.run,he]
        change F (parity (mask q) x) x = _
        rw [parity_mask]
      · intro x
        rw [Tree.bits]
        exact Nat.add_le_add_right (hc _ x) _
  · rintro ⟨t,rfl,h⟩
    exact Tree.sound readMask (fun _ => 1) ParityTree ParityTree.leaf
      (fun S F m child => ParityTree.ask (parity S) F m child) t k h

end LogRank.QueryAudit
