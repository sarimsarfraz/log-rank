module

public import LogRank.GroupFourier.Weights

/-!
# Resampling equal products

The proposal draws a second pair from the conditional product law given
regularity and the entire product character. Its target coefficient is
computed by the ordinary Fourier transform of the two normalized waves.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


open GroupTests GroupFusion TensorTest

def target (a b : A) : A :=
  if h : P.PairFull ⊤ a b then (P.pair_target h).choose else P.triv

lemma target_key {a b : A} (h : P.PairFull ⊤ a b) :
    P.key a + P.key b = P.key (P.target a b) := by
  rw [target, dite_eq_left h]
  exact (P.pair_target h).choose_spec

variable (f : G → Bool)

def eligible (a b : A) :=
  P.PairFull ⊤ a b ∧ P.probability f a ≠ 0 ∧ P.probability f b ≠ 0

def datum (z : A) (e : A × A) := P.hat z (P.wave f e.1 * P.wave f e.2)

lemma mass_pos {a b : A} (hr : P.eligible f a b) :
    0 < fiberMass P.key (P.probability f) (P.eligible f) (P.key a + P.key b) := by
  have hp := P.probability_law f
  exact fiberMass_pos P.key (P.eligible f) hp hr
    (lt_of_le_of_ne' (hp.1 _) hr.2.1) (lt_of_le_of_ne' (hp.1 _) hr.2.2)

def data : Data P (P.probability f) where
  T := P.vector f
  Q := reference P.key (P.probability f) (P.eligible f)
  regular := P.eligible f
  target := P.target
  W := fun a b => P.datum f (P.target a b)
  unit := P.vector_unit f
  swap := reference_swap _ _ (P.probability_law f)
  support := fun _ _ h => h.2
  row := by
    intro a b h
    rw [reference_row, ite_eq_left ⟨h, (P.mass_pos f h).ne'⟩]
  key := fun _ _ h => P.target_key h.1
  proposal := by
    intro a b h c d hq
    obtain ⟨_, hr, he⟩ := reference_support P.key (P.eligible f) hq
    have hk := he.symm.trans (P.target_key h.1)
    have hs := P.pair_span hr.1
    exact ⟨hs, transport hs (gram_of_key hk), transport_apply _ _,
      P.product_hat hr.1 hk (P.vector f c) (P.vector f d)⟩

def kept : G → ℂ := ∑ a, ∑ b, if P.eligible f a b then P.term f a b else 0

theorem kept_bound : P.magnitude (P.kept f) ≤ (P.magnitude (value f))⁻¹ ^ 2 +
    irregularMass (P.probability f) (P.eligible f) := by
  have hid : P.kept f = (∑ a, ∑ b, P.term f a b) -
      ∑ a, ∑ b, if P.eligible f a b then 0 else P.term f a b := by
    simp only [kept, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split <;> simp
  rw [hid]
  refine (P.magnitude_sub_le _ _).trans (add_le_add (P.total_bound f).le ?_)
  refine (P.magnitude_sum_le _ _).trans (sum_le_sum fun a _ =>
    (P.magnitude_sum_le _ _).trans (sum_le_sum fun b _ => ?_))
  by_cases h : P.eligible f a b
  · simp [h, magnitude, weight]
  simpa only [h, ite_false] using P.term_bound f a b

/-- Only the equal-key pairs contribute to the target block. -/
theorem hat_kept (z : A) : P.hat z (P.kept f) =
    ∑ a, ∑ b, (fiberWeight P.key (P.probability f) (P.eligible f) (P.key z) a b : ℂ) •
      P.datum f z (a, b) := by
  simp only [kept, map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : P.eligible f a b
  · by_cases hk : P.key a + P.key b = P.key z
    · simp [h, hk, fiberWeight, term, datum]
    simp only [h, hk, true_and, ite_false, ite_true, fiberWeight, term, wave, map_smul,
      P.product_vanish h.1 hk, smul_zero, Complex.ofReal_zero, zero_smul]
  simp [h, fiberWeight]

/-- The conditional mean multiplied by the mass of its fiber. -/
lemma mean_scaled {a b : A} (hr : P.eligible f a b) :
    (fiberMass P.key (P.probability f) (P.eligible f) (P.key a + P.key b) : ℂ) •
      (P.data f).mean a b = P.hat (P.target a b) (P.kept f) := by
  change (fiberMass P.key (P.probability f) (P.eligible f) (P.key a + P.key b) : ℂ) •
    (∑ e : A × A, (reference P.key (P.probability f) (P.eligible f) a b e.1 e.2 : ℂ) •
      P.datum f (P.target a b) e) = P.hat (P.target a b) (P.kept f)
  rw [P.hat_kept, Fintype.sum_prod_type, Finset.smul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.smul_sum]
  refine sum_congr rfl fun d _ => ?_
  change _ • ((reference P.key (P.probability f) (P.eligible f) a b c d : ℂ) •
    P.datum f (P.target a b) (c,d)) = _
  rw [smul_smul, reference, ite_eq_left hr, ← P.target_key hr.1, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (P.mass_pos f hr).ne']

end LogRank.GroupEntropy.Table
