module

public import LogRank.OrderedAlgebraic.Spec
public import LogRank.Ordered.Distinct
public import LogRank.OrderedSphere.Minor

/-!
# Witness tests for a low-dimensional lifted path
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

/-- A witness records linear independence of all lifted points. -/
def w (t : ℕ) : Test V := fun _ z => LinearIndependent ℝ (lift t ∘ z)

theorem test_minor (z : Fin k → V) :
    w t k z ↔ ∃ p : Fin k → Fin t → Probe V, (evaluated p z).det ≠ 0 :=
  exists_minor (lift t ∘ z)

theorem test_injective (z : Fin k → V) (ht : k-1 ≤ t) :
    w t k z ↔ Function.Injective z :=
  (test_minor z).trans (distinct_probe z ht).symm

theorem polynomial (t : ℕ) : PolynomialTest (w (V := V) t) := by
  intro k _
  rcases le_total t k with h|h
  · exact ⟨t,h,test_minor⟩
  exact ⟨k,le_rfl,fun z => (test_injective z (by omega)).trans (distinct_probe z (by omega))⟩

theorem pair (ht : 0 < t) (z : Fin 2 → V) : w t 2 z ↔ z 0 ≠ z 1 := by
  rw [test_injective z (by omega)]
  constructor
  · exact fun h => h.ne (by decide)
  intro h i j
  fin_cases i <;> fin_cases j <;> simp [h,h.symm]

theorem distinct (k : ℕ) (z : Fin k → V) (hz : w t k z) : Function.Injective z :=
  fun _ _ h => LinearIndependent.injective hz (congrArg (lift t) h)

/-- Translation of points is simultaneous affine substitution in each factor. -/
def translate (t : ℕ) (a : V) : Module.End ℝ (Axis V t → ℝ) :=
  LinearMap.funLeft ℝ ℝ fun q i => ((q i).1,(q i).1 a + (q i).2)

@[simp] theorem translate_lift (a z : V) : translate t a (lift t z) = lift t (z+a) := by
  ext q
  simp [translate,lift,add_assoc]

theorem shift (k : ℕ) (z : Fin k → V) (a : V) :
    w t k (fun i => z i - a) ↔ w t k z := by
  unfold w
  constructor
  · intro h
    apply LinearIndependent.of_comp (translate t (-a))
    simpa only [Function.comp_def,translate_lift,sub_eq_add_neg] using h
  intro h
  apply LinearIndependent.of_comp (translate t a)
  simpa only [Function.comp_def,translate_lift,sub_add_cancel] using h

lemma lift_mem (s : ℕ → X → Y → V) (t : ℕ) (x : X) (y : Y) {j : ℕ} (hj : j ≤ m) :
    lift t (s j x y) ∈ pathSpan s t m x y :=
  Submodule.subset_span ⟨⟨j,Nat.lt_succ_of_le hj⟩,rfl⟩

theorem quiet (h : Thin s t m k) (hr : r ≤ m) (S : Finset X) (T : Finset Y) :
    Quiet (w t) s (k+1) l r S T := by
  rintro x _ y _ ⟨τ,hτ⟩
  have : Module.Finite ℝ (pathSpan s t m x y) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  let z : Fin (k+1) → pathSpan s t m x y := fun i =>
    ⟨_,lift_mem s t x y ((mem_Icc.mp (τ i).property).2.trans hr)⟩
  have hz : LinearIndependent ℝ z :=
    LinearIndependent.of_comp (pathSpan s t m x y).subtype hτ
  have hc := hz.fintype_card_le_finrank.trans (h x y)
  rw [Fintype.card_fin] at hc
  omega

#print axioms polynomial
#print axioms quiet

end LogRank.OrderedAlgebraic
