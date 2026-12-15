module
public import LogRank.OrderedSphere.Rigidity
public import LogRank.Ordered.Detector

/-!
# Verification of the witness hypotheses for cospherical paths
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered.Sphere
open Finset
open scoped Classical RealInnerProductSpace

variable {X Y : Type}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : ℕ → X → Y → E} {m d c k : ℕ}

theorem rules (hc : Cospherical s m) (hd : Detects (affine E) s m d) :
    Rules (affine E) s m d :=
  ⟨pair,fun _ _ h => h.injective,fun _ => shift,alignment hc,hd⟩

theorem rules_of_steps [Fintype X] [Fintype Y] (hc : Cospherical s m)
    (hs : VectorSteps s m c) (hd : size m c ≤ d) : Rules (affine E) s m d :=
  rules hc ((polynomial E).detects hs hd fun _ => shift)

/-- A tuple of k+1 affinely independent points in a finite set
produces k independent vectors of the direction subspace. -/
lemma dimension {z : Fin (k+1) → E} {W : Set E} (hW : W.Finite)
    (hz : AffineIndependent ℝ z) (hm : ∀ i, z i ∈ W) :
    k ≤ Module.finrank ℝ (vectorSpan ℝ W) := by
  let V := vectorSpan ℝ W
  have : Module.Finite ℝ V := by
    change Module.Finite ℝ (vectorSpan ℝ W)
    rw [vectorSpan_eq_span_vsub_set_right ℝ (hm 0)]
    exact Module.Finite.span_of_finite ℝ (hW.image _)
  let a (i : Fin k) : {j : Fin (k+1) // j ≠ 0} := ⟨i.succ,i.succ_ne_zero⟩
  have ha : Function.Injective a := fun _ _ h => Fin.succ_injective _ (congrArg Subtype.val h)
  let v (i : Fin k) : V := ⟨z i.succ - z 0,vsub_mem_vectorSpan ℝ (hm _) (hm _)⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp V.subtype
      (((affineIndependent_iff_linearIndependent_vsub ℝ z 0).mp hz).comp a ha)
  exact (Fintype.card_fin k).ge.trans hv.fintype_card_le_finrank

theorem quiet_on {S : Finset X} {T : Finset Y} (hl : LowDim s m k) :
    Quiet (affine E) s (k+1) 0 m S T := by
  intro x _ y _ h
  obtain ⟨τ,hτ⟩ := h
  apply (hl x y).not_ge
  apply dimension (Set.finite_range _) hτ
  intro i
  exact ⟨⟨τ i,Nat.lt_succ_of_le (mem_Icc.mp (τ i).property).2⟩,rfl⟩

theorem quiet [Fintype X] [Fintype Y] (hl : LowDim s m k) :
    Quiet (affine E) s (k+1) 0 m univ univ :=
  quiet_on hl

theorem ambient [FiniteDimensional ℝ E] (s : ℕ → X → Y → E) (m : ℕ) :
    LowDim s m (Module.finrank ℝ E + 1) :=
  fun _ _ => Nat.lt_succ_of_le (Submodule.finrank_le _)

end LogRank.Ordered.Sphere
