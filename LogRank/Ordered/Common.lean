module
public import LogRank.Ordered.Probe
public import Mathlib.Algebra.Polynomial.Roots

/-! Choosing one tuple of affine experiments simultaneously by avoiding a finite set of roots. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable [Module ℝ E]

private def move (p q : Fin k → Fin t → Probe E) (u : ℝ) :=
  p + u • (q - p)

private def along (p q : Fin k → Fin t → Probe E) (z : Fin k → E) : Polynomial ℝ :=
  (Matrix.of fun i j => ∏ a,
    (Polynomial.C (observe (p i a) (z j)) +
      Polynomial.X * Polynomial.C (observe (q i a) (z j) - observe (p i a) (z j)))).det

private lemma along_eval (p q : Fin k → Fin t → Probe E) (z : Fin k → E) (u : ℝ) :
    Polynomial.eval u (along p q z) = (evaluated (move p q u) z).det := by
  rw [← Polynomial.coe_evalRingHom,along,RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.evalRingHom u (∏ a : Fin t, _) = ∏ a : Fin t, _
  rw [map_prod]
  refine prod_congr rfl fun a _ => ?_
  simp [observe,move,LinearMap.smul_apply]
  ring

theorem common (S : Finset (Fin k → E)) (t : ℕ) :
    ∃ p : Fin k → Fin t → Probe E, ∀ z ∈ S,
      (∃ q : Fin k → Fin t → Probe E, (evaluated q z).det ≠ 0) → (evaluated p z).det ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert z S _ ih =>
    obtain ⟨p,hp⟩ := ih
    by_cases h : ∃ q : Fin k → Fin t → Probe E, (evaluated q z).det ≠ 0
    · obtain ⟨q,hq⟩ := h
      let bad (w : Fin k → E) := (along p q w).roots.toFinset
      obtain ⟨u,hu⟩ := ((insert z S).biUnion bad).exists_notMem
      refine ⟨move p q u,fun w hw he hh => hu (mem_biUnion.mpr ⟨w,hw,?_⟩)⟩
      have hne : along p q w ≠ 0 := by
        intro hzero
        rcases mem_insert.mp hw with rfl|hw
        · apply hq
          simpa [move] using (along_eval p q w 1).symm.trans
            (congrArg (Polynomial.eval 1) hzero)
        · apply hp w hw he
          simpa [move] using (along_eval p q w 0).symm.trans
            (congrArg (Polynomial.eval 0) hzero)
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
        ((along_eval p q w u).trans hh))
    · refine ⟨p,fun w hw he => ?_⟩
      rcases mem_insert.mp hw with rfl|hw
      · exact (h he).elim
      exact hp w hw he

end LogRank.Ordered
