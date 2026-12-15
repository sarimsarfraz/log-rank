module
public import LogRank.Interaction.Hidden

/-!
# The hidden-list lemma with cardinal and atom bounds

The noise is chosen before the coupled next-state draws. It is enough
to bound the number of possible target states. Neither endpoint needs
to be uniform.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Finset Real Heat
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G]
  {μ : Law Ω} {X : Ω → G} {Z : Finset G} {P : Law G} {m : ℝ} {d : ℕ}

lemma surprise_of_atom_bound (hm : 1 ≤ m)
    (hP : ∀ z, 0 < P z → (2:ℝ) ^ (-m) ≤ P z) :
    ∀ z, 0 < P z → -log (P z) ≤ m := by
  intro z hz
  have hh := log_le_log (rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-m)) (hP z hz)
  rw [log_rpow (by norm_num : (0:ℝ) < 2)] at hh
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hh, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ m by linarith)]

lemma entropy_of_card_bound (hz : Z.card ≤ d) (hx : ∀ w, 0 < μ w → X w ∈ Z) :
    (μ.push X).H ≤ log (d:ℝ) := by
  obtain ⟨w, hw⟩ := μ.exists_pos
  have hs : 0 < (Z.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨X w, hx w hw⟩)
  refine ((μ.push X).H_le_log_card Z ?_).trans (log_le_log hs (Nat.cast_le.mpr hz))
  intro x hy
  obtain ⟨v, hv, rfl⟩ := (push_pos_iff _ _ _).mp hy
  exact hx v hv

variable [AddCommGroup G]

/-- Two label laws with both orientations of the transition. -/
theorem hidden_list (μ : Law Ω) (X Y a b : Ω → G) (P Q : Law G)
    (Z : Finset G) {d : ℕ} (hz : Z.card ≤ d) (hy : ∀ w, 0 < μ w → Y w ∈ Z)
    {m : ℝ} (hm : 1 ≤ m) (hP : ∀ z, 0 < P z → (2:ℝ) ^ (-m) ≤ P z)
    (hQ : ∀ z, 0 < Q z → (2:ℝ) ^ (-m) ≤ Q z)
    (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = P)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = Q)
    (ha' : ∀ w, 0 < μ w → (posterior μ Y w).push a = P)
    (hb' : ∀ w, 0 < μ w → (posterior μ Y w).push b = Q) :
    ∃ ν : Law G, ν.H ≤ 10^8 * m^2 * (1 + log (d:ℝ)) ∧
      ∀ (Δ : Type) [Fintype Δ] (θ : Law Δ) (T U V : Δ → G),
      θ.push (fun w => (T w,U w)) = μ.push (fun w => (X w,Y w)) →
      θ.push (fun w => (T w,V w)) = μ.push (fun w => (X w,Y w)) →
      θ.prob (fun w => 1/2 < tv ν (ν.shift (V w - U w))) ≤ 1/8 := by
  obtain ⟨ν,hc,ht⟩ := bipartite_coupled μ X Y a b P Q hm
    (surprise_of_atom_bound hm hP) (surprise_of_atom_bound hm hQ) hstep ha hb ha' hb'
  exact ⟨ν, hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (entropy_of_card_bound hz hy)) (by positivity)), ht⟩

/-- A common label law and equal endpoint laws. -/
theorem stationary_hidden_list (μ : Law Ω) (X Y a b : Ω → G) (P : Law G)
    (Z : Finset G) {d : ℕ} (hz : Z.card ≤ d) (hy : ∀ w, 0 < μ w → X w ∈ Z)
    {m : ℝ} (hm : 1 ≤ m) (hP : ∀ z, 0 < P z → (2:ℝ) ^ (-m) ≤ P z)
    (hstation : μ.push X = μ.push Y)
    (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = P)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = P) :
    ∃ ν : Law G, ν.H ≤ 10^8 * m^2 * (1 + log (d:ℝ)) ∧
      ∀ (Δ : Type) [Fintype Δ] (θ : Law Δ) (T U V : Δ → G),
      θ.push (fun w => (T w,U w)) = μ.push (fun w => (X w,Y w)) →
      θ.push (fun w => (T w,V w)) = μ.push (fun w => (X w,Y w)) →
      θ.prob (fun w => 1/2 < tv ν (ν.shift (V w - U w))) ≤ 1/8 := by
  obtain ⟨ν,hc,ht⟩ := stationary_coupled μ X Y a b P hm
    (surprise_of_atom_bound hm hP) hstation hstep ha hb
  exact ⟨ν, hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (entropy_of_card_bound hz hy)) (by positivity)), ht⟩

end LogRank.Interaction
