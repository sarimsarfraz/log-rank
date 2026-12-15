module
public import LogRank.PPTWedge.Main

/-! Splitting twice as many sites into two independently permutable groups. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


/-- The same product-state bound extends to the entire separable hull. -/
lemma hull_bound {A B : Type} [Fintype A] [Fintype B] {M : Mat (A × B)} {p : ℝ}
    (h : ∀ α β, score M α β ≤ p) {W : Mat (A × B)}
    (hw : W ∈ convexHull ℝ (Set.range fun x : State A × State B => x.1.A ⊗ₖ x.2.A)) :
    (M * W).trace.re ≤ p := by
  have hc : Convex ℝ {X | (M * X).trace.re ≤ p} := by
    intro X hX Y hY a b ha hb hab
    change (M * X).trace.re ≤ p at hX
    change (M * Y).trace.re ≤ p at hY
    change (M * (a • X + b • Y)).trace.re ≤ p
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)).trans_eq
      (by rw [← add_mul, hab, one_mul])
  refine convexHull_min ?_ hc hw
  rintro _ ⟨⟨α,β⟩,rfl⟩
  exact h α β

abbrev Sides (k : ℕ) := Fin k ⊕ Fin k

/-- The universal disjoint-union labels expose the two groups without
identifying any two sites. Every cross-group marginal scores one. -/
def TwoSided (k : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (w : (Sides k → B) → ℂ) (M : Mat (B × B)),
    Fintype.card B = (8 * k).choose 4 ∧
    (∀ (σ τ : Perm (Fin k)) (s : Sides k → B), w (s ∘ Equiv.sumCongr σ τ) = w s) ∧
    M.PosSemidef ∧ (1 - M).PosSemidef ∧ SepPositive M ∧
    (∀ α β : State B, score M α β ≤ 2 / 3) ∧
    ∃ hw : ∑ x, ‖w x‖ ^ 2 = 1, ∀ i j : Fin k,
      (M * ((ket w hw).retain (pair B (Sum.inl_ne_inr (a := i) (b := j)))).A).trace.re = 1

lemma four_properties (H : Type) [Fintype H] [DecidableEq H] :
    (testFour H).PosSemidef ∧ (1 - testFour H).PosSemidef ∧ SepPositive (testFour H) :=
  ⟨effect_psd _ _, effect_complement _ _ (isometry _) (isometry _), effect_separable _ _⟩

theorem two_sided (k : ℕ) : TwoSided k := by
  obtain ⟨w, hs, hw, hp⟩ := symmetric_perfect (Sides k)
  obtain ⟨hm, hc, hsep⟩ := four_properties (Letters (Sides k))
  refine ⟨Local (Sides k), inferInstance, w, testFour (Letters (Sides k)), ?_, fun σ τ => hs (Equiv.sumCongr σ τ),
    hm, ?_, hsep, sound_four, hw, fun i j => hp (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr⟩
  · rw [dimension, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
    congr 1
    omega
  · convert hc using 2
    congr
    exact Subsingleton.elim _ _

end LogRank.PPT.Wedge
