module
public import LogRank.Stretched.Square.Failures
public import LogRank.Stretched.Square.Posterior

/-!
# An upper bound on the expected coefficient norm of the square

Expand in ordered pairs of labels. Pay the posterior product error once,
then use a single monomial code for each sum of labels, paying twice the
probability of an exceptional pair. The remaining coefficient sum is
bounded by the norm of the convolution square, since the character twist
has constant modulus one on each fiber. No lower bound on the weight of
a label or sum is needed.
-/

@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

namespace Square

def discarded (η : Law G) (D : ℕ) (M : G → Finset I) (W : I → Finset G) (n : ℕ) (q : G) : ℝ :=
  ∑ a, ∑ c, Rows.b η n q a c * if ¬ Regular D M W (a,c) then 1 else 0

omit [Fintype I] [DecidableEq I] in
lemma excluded (η : Law G) {σ χ : G → ℂ} (hσ : ∀ a, ‖σ a‖ = 1) (hχ : ∀ a, ‖χ a‖ = 1)
    (D : ℕ) (M : G → Finset I) (W : I → Finset G) (n : ℕ) (q : G) :
    (∑ p ∈ univ \ good D M W, ‖actual η σ χ n q p‖) = discarded η D M W n q := by
  have he : univ \ good D M W = univ.filter fun p => ¬ Regular D M W p := by
    ext
    simp
  rw [he, sum_filter, Fintype.sum_prod_type]
  simp only [discarded, actual_norm η hσ hχ, mul_ite, mul_one, mul_zero]

lemma pointwise (η : Law G) {σ χ : G → ℂ} (hσ : ∀ a, ‖σ a‖ = 1) (hχ : ∀ a, ‖χ a‖ = 1)
    (D : ℕ) (K : ℝ) (x : I → G) (W : I → Finset G) :
    squareMass (sets I D) (poly η K σ χ x) ≤
      mass univ (fun p : G × G => p.1 + p.2)
        (actual η σ χ (Fintype.card I) (∑ i, x i)) +
      Rows.gap η (Fintype.card I) (∑ i, x i) +
      2 * discarded η D (Rows.J η K x) W (Fintype.card I) (∑ i, x i) := by
  let M := Rows.J η K x
  let n := Fintype.card I
  let q := ∑ i, x i
  have ht := mass_transfer (k := fun p => Inventory.code (pair M p))
    (l := fun p => tag D M W (p.1 + p.2)) (independent η σ χ n q) (actual η σ χ n q)
    good_subset (fun _ hp => tag_eq hp)
  rw [disparity η hσ hχ, excluded η hσ hχ] at ht
  have hc := mass_coarsen univ (fun p : G × G => p.1 + p.2) (actual η σ χ n q) (tag D M W)
  rw [square_eq]
  exact ht.trans (add_le_add (add_le_add hc le_rfl) le_rfl)

lemma E_discarded (η : Law G) (D : ℕ) (K : ℝ) (W : I → (I → G) → Finset G)
    {j k : I} (hjk : j ≠ k) :
    (η.samples I).E (fun x => discarded η D (Rows.J η K x) (fun i => W i x)
      (Fintype.card I) (∑ i, x i)) =
    (Rows.draw η I).prob (fun t =>
      ¬ Regular D (Rows.J η K t.1) (fun i => W i t.1) (t.2 j, t.2 k)) := by
  rw [prob_E]
  refine Eq.trans (Rows.E_b η hjk (fun x a c =>
    if ¬ Regular D (Rows.J η K x) (fun i => W i x) (a,c) then 1 else 0)).symm ?_
  refine E_congr _ fun t _ => ?_
  by_cases h : Regular D (Rows.J η K t.1) (fun i => W i t.1) (t.2 j, t.2 k) <;> simp [h]

end Square

open Square

/-- The small-square estimate holds for every fixed character. -/
theorem square_upper (h : Scale d D (Fintype.card I) K L)
    (σ χ : G → ℂ) (hσ : ∀ a, ‖σ a‖ = 1) (hχ : ∀ a, ‖χ a‖ = 1)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b)
    (hgap : (η.walk (Fintype.card I)).E (Rows.gap η (Fintype.card I)) ≤
      exp (-40 * (D:ℝ)^2))
    (hdis : ∀ j k : I, j ≠ k → (Rows.draw η I).prob
      (fun t => ¬ Disjoint (Rows.J η K t.1 (t.2 j)) (Rows.J η K t.1 (t.2 k))) ≤
      exp (-50 * (D:ℝ)^2))
    (hparent : ∀ j : I,
      (Rows.draw η I).prob (fun t => D < (Rows.J η K t.1 (t.2 j)).card) ≤ exp (-L/3))
    (W : I → (I → G) → Finset G)
    (hw : ∀ i x y, (∀ k, k ≠ i → x k = y k) → W i x = W i y)
    (hwc : ∀ i x, ((W i x).card : ℝ) ≤ exp L)
    (hwm : ∀ i j, (Rows.draw η I).prob
      (fun t => i ∉ Rows.J η K t.1 (t.2 j) ∧ t.2 j ∉ W i t.1) ≤ 2 * exp (-L/2)) :
    (η.samples I).E (fun x => squareMass (sets I D) (poly η K σ χ x)) ≤
    (∑ s, ‖convSq (fun a => (η a : ℂ) * σ a) s‖) + 2 * exp (-40 * (D:ℝ)^2) := by
  obtain ⟨j,k,hjk⟩ := Fintype.one_lt_card_iff.mp h.n_two
  have hu := (η.samples I).E_mono fun x _ => pointwise η hσ hχ D K x (fun i => W i x)
  rw [E_add, E_add, E_mul_left, E_discarded η D K W hjk,
    η.E_samples_sum (fun q => Square.mass univ (fun p : G × G => p.1 + p.2)
      (actual η σ χ (Fintype.card I) q)),
    η.E_samples_sum (Rows.gap η (Fintype.card I))] at hu
  have hm := E_mass_actual η hχ hadd σ (Fintype.card I)
  have hp := prob_irregular h hparent W hw hwc hwm hdis hjk
  linarith only [hu, hm, hp, hgap]

end LogRank.Stretched
