module

public import LogRank.Ramsey.Maximum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The finite obstruction for separated phase products. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank

open Ramsey

/-- A finite coloring of the circle with monochromatic sets of diameter
strictly less than one half. Extend the coloring to all other points
arbitrarily so absent edges need no phase condition. -/
private lemma small_colors :
    ∃ s : Set ℂ, s.Finite ∧ ∃ c : ℂ → s,
      ∀ z w, ‖z‖ = 1 → ‖w‖ = 1 → c z = c w → ‖z - w‖ < 1 / 2 := by
  obtain ⟨s, _, hs, hcover⟩ :=
    (isCompact_sphere (0 : ℂ) 1).finite_cover_balls (show 0 < (1 / 4 : ℝ) by norm_num)
  let u : ℂ → ℂ := fun z => if ‖z‖ = 1 then z else 1
  have h (z : ℂ) : ∃ x : s, dist (u z) x < 1 / 4 := by
    have hu : u z ∈ Metric.sphere (0 : ℂ) 1 := by
      by_cases hz : ‖z‖ = 1 <;> simp [u, hz]
    obtain ⟨x, hx, hdist⟩ := Set.mem_iUnion₂.mp (hcover hu)
    exact ⟨⟨x, hx⟩, Metric.mem_ball.mp hdist⟩
  choose c hc using h
  refine ⟨s, hs, c, ?_⟩
  intro z w hz hw he
  have hz' := hc z
  have hw' := hc w
  simp only [u, hz, hw, ite_true, he] at hz' hw'
  rw [← dist_eq_norm]
  have ht := dist_triangle z (c w : ℂ) w
  rw [dist_comm (c w : ℂ) w] at ht
  linarith

private lemma products_close {x y a b : ℂ}
    (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) (hx : ‖x - a‖ < 1 / 2) (hb : ‖y - b‖ < 1 / 2) :
    ‖x * y - a * b‖ < 1 := by
  rw [show x * y - a * b = (x - a) * y + a * (y - b) by ring]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul, norm_mul, hy, ha, mul_one, one_mul]
  linarith

/-- No sufficiently long family of complete copies can be closed under
repartition of any two disjoint edges with a unit jump in the phase product. -/
theorem ramsey_obstruction (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, 0 < N ∧
    ∀ (E : Finset (Finset (Fin N × Fin k))) (z : Finset (Fin N × Fin k) → ℂ),
    (∀ e ∈ E, e.card = k ∧ ‖z e‖ = 1) →
    (∀ i : Fin N, (univ.image fun j : Fin k => (i,j)) ∈ E) →
    (∀ e ∈ E, ∀ f ∈ E, Disjoint e f →
      ∃ a ∈ E, ∃ b ∈ E, Disjoint a b ∧ a ∪ b = e ∪ f ∧
        1 ≤ ‖z e * z f - z a * z b‖) → False := by
  obtain ⟨s, hs, color, hcolor⟩ := small_colors
  let _ := hs.fintype
  obtain ⟨N, hN, hr⟩ := finite_ramsey (Set s) (2 * k)
  refine ⟨N, hN, ?_⟩
  intro E z hE hcopy hswap
  let c := fun e => color (z e)
  obtain ⟨T, hT, hh⟩ := hr (palette E c)
  have hlen : ∀ e ∈ E, (touch e).card ≤ k :=
    fun e he => card_image_le.trans_eq (hE _ he).1
  have hstart : ∃ e ∈ E, touch e ⊆ T := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < T.card by omega)
    refine ⟨_, hcopy i, image_subset_iff.mpr ?_⟩
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact hi
  obtain ⟨e, he, f, hf, hd, hpair⟩ := rigid_pair hh hT.ge hlen hstart
  obtain ⟨a, ha, b, hb, _, hu, hsep⟩ := hswap e he f hf hd
  obtain ⟨hea, hfb⟩ := hpair a ha b hb hu
  exact (not_lt_of_ge hsep) (products_close (hE _ hf).2 (hE _ ha).2
    (hcolor _ _ (hE _ he).2 (hE _ ha).2 hea) (hcolor _ _ (hE _ hf).2 (hE _ hb).2 hfb))

end LogRank
