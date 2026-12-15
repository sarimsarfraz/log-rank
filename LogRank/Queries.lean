module
public import LogRank.Trees

/-!
# Query trees with an allowed set of characters

An internal query costs one here. Bit accounting is done after lifting
all the queries to the full domain, where the order bound applies.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LogRank
variable {G : Type} [AddCommGroup G]

inductive Queries (Q : AddChar G ℂ → Prop) : (G → Bool) → ℕ → Prop
  | leaf (b : Bool) (n : ℕ) : Queries Q (fun _ => b) n
  | ask (q : AddChar G ℂ) (hq : Q q) (F : ℂ → G → Bool) (n : ℕ)
      (child : ∀ z, Queries Q (F z) n) : Queries Q (fun x => F (q x) x) (n + 1)

variable {Q : AddChar G ℂ → Prop} {f : G → Bool} {n : ℕ}

lemma Queries.mono (h : Queries Q f n) {m : ℕ} (hle : n ≤ m) : Queries Q f m := by
  induction h generalizing m with
  | leaf c _ => exact .leaf c m
  | ask q hq F n _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .ask q hq F m (fun i => ih i (by omega))

lemma Queries.toCharacterTree (h : Queries Q f n) {b : ℕ}
    (hb : ∀ q, Q q → Nat.clog 2 (addOrderOf q) ≤ b) :
    CharacterTree f (n * b) := by
  induction h with
  | leaf c _ => exact .leaf c _
  | ask q hq F n _ ih =>
    rw [Nat.succ_mul]
    exact (CharacterTree.ask q F (n * b) ih).mono (Nat.add_le_add_left (hb q hq) _)

lemma binary_char (hG : ∀ x : G, x + x = 0) (q : AddChar G ℂ) (x : G) :
    q x = 1 ∨ q x = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq, ← AddChar.map_add_eq_mul, hG, AddChar.map_zero_eq_one]

lemma parity_code (hG : ∀ x : G, x + x = 0) (q : AddChar G ℂ) :
    ∃ (p : G →+ ZMod 2) (d : ZMod 2 → ℂ), ∀ x, d (p x) = q x := by
  let p : G →+ ZMod 2 :=
    { toFun := fun x => if q x = 1 then 0 else 1
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [AddChar.map_add_eq_mul]
        rcases binary_char hG q x with hx | hx <;>
          rcases binary_char hG q y with hy | hy <;> norm_num [hx, hy]
        decide }
  refine ⟨p, fun b => if b = 0 then 1 else -1, ?_⟩
  intro x
  rcases binary_char hG q x with hx | hx <;> norm_num [p, hx]

lemma Queries.toParityTree (h : Queries Q f n) (hG : ∀ x : G, x + x = 0) :
    ParityTree f n := by
  induction h with
  | leaf c n => exact .leaf c n
  | ask q hq F n _ ih =>
    obtain ⟨p, d, hd⟩ := parity_code hG q
    simpa only [hd] using ParityTree.ask p (fun b => F (d b)) n fun b => ih _

lemma CharacterTree.toParityTree [Fintype G] (h : CharacterTree f n)
    (hG : ∀ x : G, x + x = 0) : ParityTree f n := by
  induction h with
  | leaf c n => exact .leaf c n
  | ask q F n _ ih =>
    by_cases hq : q = 0
    · subst q
      simpa using (ih 1).mono (Nat.le_add_right n (Nat.clog 2 (addOrderOf (0 : AddChar G ℂ))))
    have ho : 1 < addOrderOf q := by
      have h₁ := addOrderOf_pos q
      have h₂ : addOrderOf q ≠ 1 := fun he => hq (by
        simpa only [he, one_smul] using addOrderOf_nsmul_eq_zero q)
      omega
    obtain ⟨p, d, hd⟩ := parity_code hG q
    have hc := ParityTree.ask p (fun b => F (d b)) n fun b => ih _
    simp only [hd] at hc
    exact hc.mono (Nat.add_le_add_left (Nat.clog_pos (by decide) ho) _)

lemma cube_double (m : ℕ) (x : Cube m) : x + x = 0 := by
  funext i
  change x i + x i = 0
  exact (by decide : ∀ b : ZMod 2, b + b = 0) (x i)

/-- A fixed batch of queries can be followed by a different continuation on
each possible answer list. -/
lemma Queries.batch (B : Finset (AddChar G ℂ)) (hB : ∀ q ∈ B, Q q)
    (F : (AddChar G ℂ → ℂ) → G → Bool) (hF : ∀ z, Queries Q (F z) n) :
    Queries Q (fun x => F (fun q => if q ∈ B then q x else 0) x) (n + B.card) := by
  induction B using Finset.induction_on generalizing F with
  | empty => simpa using hF (fun _ => 0)
  | @insert q B hq ih =>
    let H (v : ℂ) (z : AddChar G ℂ → ℂ) := F (fun s => if s = q then v else z s)
    have h := Queries.ask q (hB q (mem_insert_self _ _))
      (fun v x => H v (fun s => if s ∈ B then s x else 0) x) (n + B.card)
      (fun v => ih (fun s hs => hB s (mem_insert_of_mem hs)) (H v) (fun z => hF _))
    rw [card_insert_of_notMem hq, ← Nat.add_assoc]
    convert h using 1
    funext x
    unfold H
    congr 2
    funext s
    by_cases hs : s = q <;> simp [hs]

lemma Queries.of_fibers (B : Finset (AddChar G ℂ)) (hB : ∀ q ∈ B, Q q)
    (h : ∀ a : G, ∃ g, Queries Q g n ∧
      ∀ x, (∀ q ∈ B, q x = q a) → g x = f x) :
    Queries Q f (n + B.card) := by
  have hh (z : AddChar G ℂ → ℂ) :
      ∃ g, Queries Q g n ∧ ∀ x, (∀ q ∈ B, q x = z q) → g x = f x := by
    by_cases he : ∃ a : G, ∀ q ∈ B, q a = z q
    · obtain ⟨a, ha⟩ := he
      obtain ⟨g, hg, hga⟩ := h a
      exact ⟨g, hg, fun x hx => hga x fun q hq => (hx q hq).trans (ha q hq).symm⟩
    · exact ⟨_, .leaf false n, fun x hx => (he ⟨x, hx⟩).elim⟩
  choose F hF hF' using hh
  convert Queries.batch B hB F hF using 1
  funext x
  exact (hF' _ x fun q hq => (ite_eq_left hq).symm).symm

end LogRank
