module

public import SpecAudit

/-!
# Comparing the two textbook specifications

This supplementary check is outside the proof import graph. Run from the root
of the verified project with  lake env lean scripts/ProtocolEquivalence.lean

The tree, depth, evaluation, realization lemma and type of ReferenceStatement
are transcribed from the frozen independent_spec_check.lean. The namespace
isolates these names. The statements differ only by the names of the trees,
their evaluators and their depth functions, and redundant parentheses.
The equivalence proof translates witnesses without invoking the rank bound.
-/
@[expose] public section
noncomputable section
namespace ReleaseComparison

set_option genCtorIdx false in
inductive AuditTree (X Y : Type) where
  | output (b : Bool)
  | aliceSends (bit : X → Bool) (left right : AuditTree X Y)
  | bobSends (bit : Y → Bool) (left right : AuditTree X Y)

def AuditTree.depth {X Y : Type} : AuditTree X Y → ℕ
  | .output _ => 0
  | .aliceSends _ l r => max l.depth r.depth + 1
  | .bobSends _ l r => max l.depth r.depth + 1

def AuditTree.eval {X Y : Type} : AuditTree X Y → X → Y → Bool
  | .output b, _, _ => b
  | .aliceSends bit l r, x, y => if bit x then r.eval x y else l.eval x y
  | .bobSends bit l r, x, y => if bit y then r.eval x y else l.eval x y

lemma audit_realize {X Y : Type} {f : X → Y → Bool} {n : ℕ} (h : LogRank.Protocol f n) :
    ∃ t : AuditTree X Y, (∀ x y, t.eval x y = f x y) ∧ t.depth ≤ n := by
  induction h with
  | leaf b n =>
    exact ⟨.output b, fun _ _ => rfl, Nat.zero_le _⟩
  | alice q F n _ ih =>
    obtain ⟨tl, htl, hdl⟩ := ih false
    obtain ⟨tr, htr, hdr⟩ := ih true
    refine ⟨.aliceSends q tl tr, ?_, Nat.succ_le_succ (max_le hdl hdr)⟩
    intro x y
    simp only [AuditTree.eval]
    cases hq : q x
    · simpa [hq] using htl x y
    · simpa [hq] using htr x y
  | bob q F n _ ih =>
    obtain ⟨tl, htl, hdl⟩ := ih false
    obtain ⟨tr, htr, hdr⟩ := ih true
    refine ⟨.bobSends q tl tr, ?_, Nat.succ_le_succ (max_le hdl hdr)⟩
    intro x y
    simp only [AuditTree.eval]
    cases hq : q y
    · simpa [hq] using htl x y
    · simpa [hq] using htr x y

/-- The reference specification, including its quantifier order. -/
def ReferenceStatement : Prop :=
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
        (∀ x y, M x y = 0 ∨ M x y = 1) →
        ∃ t : AuditTree X Y,
          (∀ x y, (if t.eval x y then (1 : ℝ) else 0) = M x y) ∧
          (t.depth : ℝ) ≤ Real.exp (C * (Real.log (2 + (M.rank : ℝ))) ^ (1 - c))

/-- The statement in SpecAudit.lean. -/
def ReleaseStatement : Prop :=
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
        (∀ x y, M x y = 0 ∨ M x y = 1) →
        ∃ t : TextbookProtocol X Y,
          (∀ x y, (if t.eval x y then (1 : ℝ) else 0) = M x y) ∧
          (t.depth : ℝ) ≤ Real.exp (C * Real.log (2 + (M.rank : ℝ)) ^ (1 - c))

variable {X Y : Type}

def forward : AuditTree X Y → TextbookProtocol X Y
  | .output b => .output b
  | .aliceSends q l r => .alice q (forward l) (forward r)
  | .bobSends q l r => .bob q (forward l) (forward r)

def backward : TextbookProtocol X Y → AuditTree X Y
  | .output b => .output b
  | .alice q l r => .aliceSends q (backward l) (backward r)
  | .bob q l r => .bobSends q (backward l) (backward r)

theorem left_inverse (t : AuditTree X Y) : backward (forward t) = t := by
  induction t <;> simp_all [forward, backward]

theorem right_inverse (t : TextbookProtocol X Y) : forward (backward t) = t := by
  induction t <;> simp_all [forward, backward]

theorem depth_forward (t : AuditTree X Y) : (forward t).depth = t.depth := by
  induction t <;> simp_all [forward, AuditTree.depth, TextbookProtocol.depth]

theorem eval_forward (t : AuditTree X Y) (x : X) (y : Y) :
    (forward t).eval x y = t.eval x y := by
  induction t <;> simp_all [forward, AuditTree.eval, TextbookProtocol.eval]

theorem depth_backward (t : TextbookProtocol X Y) : (backward t).depth = t.depth := by
  rw [← depth_forward (backward t), right_inverse]

theorem eval_backward (t : TextbookProtocol X Y) (x : X) (y : Y) :
    (backward t).eval x y = t.eval x y := by
  rw [← eval_forward (backward t) x y, right_inverse]

/-- Preserve both constants, each input matrix and the entire tree. -/
theorem same_statement : ReleaseStatement ↔ ReferenceStatement := by
  constructor
  · rintro ⟨C, c, hC, hc, hc', h⟩
    refine ⟨C, c, hC, hc, hc', ?_⟩
    intro U V _ _ M hM
    obtain ⟨t, ht, hd⟩ := h M hM
    exact ⟨backward t, by simpa only [eval_backward] using ht,
      by simpa only [depth_backward] using hd⟩
  · rintro ⟨C, c, hC, hc, hc', h⟩
    refine ⟨C, c, hC, hc, hc', ?_⟩
    intro U V _ _ M hM
    obtain ⟨t, ht, hd⟩ := h M hM
    exact ⟨forward t, by simpa only [eval_forward] using ht,
      by simpa only [depth_forward] using hd⟩

/-- A tree of depth at most n is a protocol with budget n, including unused bits. -/
theorem sound (t : TextbookProtocol X Y) (n : ℕ) (h : t.depth ≤ n) :
    LogRank.Protocol t.eval n := by
  induction t generalizing n with
  | output b => exact LogRank.Protocol.leaf b n
  | alice q l r il ir =>
    rw [TextbookProtocol.depth] at h
    cases n with
    | zero => omega
    | succ n =>
      have he : (TextbookProtocol.alice q l r).eval =
          fun x y => (if q x then r else l).eval x y := by
        funext x y
        cases eq : q x <;> simp [TextbookProtocol.eval, eq]
      rw [he]
      apply LogRank.Protocol.alice q (fun b => (if b then r else l).eval) n
      intro b
      cases b
      · exact il n (by omega)
      · exact ir n (by omega)
  | bob q l r il ir =>
    rw [TextbookProtocol.depth] at h
    cases n with
    | zero => omega
    | succ n =>
      have he : (TextbookProtocol.bob q l r).eval =
          fun x y => (if q y then r else l).eval x y := by
        funext x y
        cases eq : q y <;> simp [TextbookProtocol.eval, eq]
      rw [he]
      apply LogRank.Protocol.bob q (fun b => (if b then r else l).eval) n
      intro b
      cases b
      · exact il n (by omega)
      · exact ir n (by omega)

/-- No finiteness or nonemptiness hypothesis is needed for the tree equivalence. -/
theorem budget_iff (f : X → Y → Bool) (n : ℕ) :
    LogRank.Protocol f n ↔
      ∃ t : TextbookProtocol X Y, (∀ x y, t.eval x y = f x y) ∧ t.depth ≤ n := by
  constructor
  · intro h
    obtain ⟨t, ht, hd⟩ := audit_realize h
    exact ⟨forward t, fun x y => (eval_forward t x y).trans (ht x y),
      (depth_forward t).trans_le hd⟩
  · rintro ⟨t, ht, hd⟩
    rw [← show t.eval = f from funext fun x => funext (ht x)]
    exact sound t n hd

theorem reference_from_release : ReferenceStatement :=
  same_statement.mp textbook_stretched_exp_log_rank

#print axioms left_inverse
#print axioms right_inverse
#print axioms depth_forward
#print axioms eval_forward
#print axioms depth_backward
#print axioms eval_backward
#print axioms same_statement
#print axioms sound
#print axioms budget_iff
#print axioms reference_from_release

end ReleaseComparison
