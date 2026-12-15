module

public import LogRank.TangentRun.Complete

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Suppress the compiler-only constructor index, as for PaperAudit.Tree.
set_option genCtorIdx false in
inductive TextbookProtocol (X Y : Type) where
  | output (b : Bool)
  | alice (q : X → Bool) (left right : TextbookProtocol X Y)
  | bob (q : Y → Bool) (left right : TextbookProtocol X Y)

variable {X Y V : Type}

def TextbookProtocol.depth : TextbookProtocol X Y → ℕ
  | .output _ => 0
  | .alice _ l r | .bob _ l r => max l.depth r.depth + 1

def TextbookProtocol.eval : TextbookProtocol X Y → X → Y → Bool
  | .output b, _, _ => b
  | .alice q l r, x, y => if q x then r.eval x y else l.eval x y
  | .bob q l r, x, y => if q y then r.eval x y else l.eval x y

private theorem realize_tree {f : X → Y → Bool} {n : ℕ} (h : LogRank.Protocol f n) :
    ∃ t : TextbookProtocol X Y, (∀ x y, t.eval x y = f x y) ∧ t.depth ≤ n := by
  induction h with
  | leaf b n => exact ⟨.output b, fun _ _ => rfl, Nat.zero_le _⟩
  | alice q F n _ ih =>
    obtain ⟨l, hl, dl⟩ := ih false
    obtain ⟨r, hr, dr⟩ := ih true
    refine ⟨.alice q l r, ?_, Nat.succ_le_succ (max_le dl dr)⟩
    intro x y
    cases e : q x <;> simp [TextbookProtocol.eval, e, hl, hr]
  | bob q F n _ ih =>
    obtain ⟨l, hl, dl⟩ := ih false
    obtain ⟨r, hr, dr⟩ := ih true
    refine ⟨.bob q l r, ?_, Nat.succ_le_succ (max_le dl dr)⟩
    intro x y
    cases e : q y <;> simp [TextbookProtocol.eval, e, hl, hr]

/-- Literal zero-one entries, ordinary real matrix rank, worst-case bit depth. -/
theorem textbook_stretched_exp_log_rank :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
        (∀ x y, M x y = 0 ∨ M x y = 1) →
        ∃ t : TextbookProtocol X Y,
          (∀ x y, (if t.eval x y then (1 : ℝ) else 0) = M x y) ∧
          (t.depth : ℝ) ≤ Real.exp (C * Real.log (2 + (M.rank : ℝ)) ^ (1 - c)) := by
  classical
  obtain ⟨C, c, hC, hc, hc1, h⟩ := LogRank.tangent_bound
  refine ⟨C, c, hC, hc, hc1, ?_⟩
  intro X Y _ _ M hM
  let g : Bool → ℝ := fun b => if b then 1 else 0
  have hg : Function.Injective g := by
    rintro (_|_) (_|_) <;> simp [g]
  let f := fun x y => decide (M x y = 1)
  have hm : (Matrix.of fun x y => g (f x y)) = M := by
    ext x y
    rcases hM x y with he | he <;> simp [g, f, he]
  obtain ⟨n, hp, hn⟩ := (h g hg f).1
  rw [hm] at hn
  obtain ⟨t, ht, hd⟩ := realize_tree hp
  refine ⟨t, fun x y => ?_, (Nat.cast_le.mpr hd).trans hn⟩
  rw [ht]
  exact congrFun (congrFun hm x) y

#print axioms textbook_stretched_exp_log_rank

/-- Equal diagonal transcripts force the same answer on the crossed pair. -/
private theorem diagonal (t : TextbookProtocol V V) :
    ∃ k : V → ℕ, (∀ x, k x < 2 ^ t.depth) ∧
      ∀ x y, k x = k y → t.eval x y = t.eval x x := by
  induction t with
  | output b => exact ⟨fun _ => 0, fun _ => by simp [TextbookProtocol.depth], fun _ _ _ => rfl⟩
  | alice q l r il ir | bob q l r il ir =>
    obtain ⟨a, ha, ea⟩ := il
    obtain ⟨b, hb, eb⟩ := ir
    refine ⟨fun x => if q x then 2 * b x + 1 else 2 * a x, ?_, ?_⟩
    · intro x
      have hl := (ha x).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left l.depth r.depth))
      have hr := (hb x).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right l.depth r.depth))
      simp only [TextbookProtocol.depth, pow_succ]
      split <;> omega
    · intro x y
      cases ex : q x <;> cases ey : q y <;> simp [TextbookProtocol.eval, ex, ey]
      all_goals intro h
      all_goals first | exact ea x y (by omega) | exact eb x y (by omega) | omega

/-- A proper coloring of every loopless zero-one adjacency matrix, even if directed. -/
theorem textbook_coloring :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ {V : Type} [Fintype V] (A : Matrix V V ℝ),
        (∀ x y, A x y = 0 ∨ A x y = 1) → (∀ x, A x x = 0) →
        ∃ n : ℕ, (n : ℝ) ≤ Real.exp (C * Real.log (2 + (A.rank : ℝ)) ^ (1 - c)) ∧
          ∃ color : V → Fin (2 ^ n), ∀ x y, A x y = 1 → color x ≠ color y := by
  obtain ⟨C, c, hC, hc, hc1, h⟩ := textbook_stretched_exp_log_rank
  refine ⟨C, c, hC, hc, hc1, ?_⟩
  intro V _ A hA loop
  obtain ⟨t, ht, hd⟩ := h A hA
  obtain ⟨k, hk, cross⟩ := diagonal t
  refine ⟨t.depth, hd, fun x => ⟨k x, hk x⟩, fun x y edge eq => ?_⟩
  have he := cross x y (congrArg Fin.val eq)
  rw [← ht, he, ht, loop] at edge
  exact zero_ne_one edge

#print axioms textbook_coloring
