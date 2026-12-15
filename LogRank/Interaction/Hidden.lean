module
public import LogRank.Interaction.Hidden.Iteration
public import LogRank.Interaction.Hidden.Coupling
public import LogRank.Interaction.Hidden.Lazy

/-!
# The hidden-list walk in a finite abelian group

These statements use natural logarithms. The entropy bound is quadratic
in the maximal surprise m of a positive label atom and linear in one plus
the state entropy. One independent filler per hidden label suffices.

In the stationary version the two labels have one common marginal law.
In the bipartite version the label laws may differ and the transition must
be available in both directions. The noise in each coupling theorem is
chosen before the coupling, even when its sample space differs from the
original one.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Finset Real Heat Hidden
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G] [AddCommGroup G]

/-- An actual next-state displacement, using a lazy step internally. -/
theorem stationary_shift (μ : Law Ω) (X Y a b : Ω → G) (P : Law G)
    {m : ℝ} (hm : 1 ≤ m) (hP : ∀ z, 0 < P z → -log (P z) ≤ m)
    (hstation : μ.push X = μ.push Y)
    (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = P)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = P) :
    ∃ ν : Law G, ν.H ≤ 10^8 * m^2 * (1 + (μ.push X).H) ∧
      μ.prob (fun w => 1/2 < tv ν (ν.shift (Y w - X w))) ≤ 1/8 := by
  apply Hidden.iterate μ X Y (μ.push X) hm
  intro ν
  exact ⟨advance P P ν, by linarith only [advance_entropy hP hP ν, hm],
    lazy_drop hm hP hstation hstep ha hb ν⟩

/-- The stationary walk, simultaneously for all couplings of the two
next states from a common start. Independence is unnecessary. -/
theorem stationary_coupled (μ : Law Ω) (X Y a b : Ω → G) (P : Law G)
    {m : ℝ} (hm : 1 ≤ m) (hP : ∀ z, 0 < P z → -log (P z) ≤ m)
    (hstation : μ.push X = μ.push Y)
    (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = P)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = P) :
    ∃ ν : Law G, ν.H ≤ 10^8 * m^2 * (1 + (μ.push X).H) ∧
      ∀ (Δ : Type) [Fintype Δ] (θ : Law Δ) (T U V : Δ → G),
      θ.push (fun w => (T w,U w)) = μ.push (fun w => (X w,Y w)) →
      θ.push (fun w => (T w,V w)) = μ.push (fun w => (X w,Y w)) →
      θ.prob (fun w => 1/2 < tv ν (ν.shift (V w - U w))) ≤ 1/8 := by
  have hd (ν : Law G) := posterior_drop hm hP hstep ha hb ν
  have hi (ν : Law G) : ∃ ν' : Law G, ν'.H ≤ ν.H + 4 * m ∧
      144 * m * potential (μ.push X) ν' + 4 * risk μ (posterior μ X) Y ν ≤
        144 * m * potential (μ.push X) ν := by
    refine ⟨advance P P ν, by linarith only [advance_entropy hP hP ν, hm], ?_⟩
    have ht := hd ν
    rw [← hstation] at ht
    linarith only [ht]
  obtain ⟨ν, hc, hl⟩ := find_noise (μ.push X) (fun ν => 4 * risk μ (posterior μ X) Y ν) hm hi
  exact ⟨ν, hc, fun _ _ _ _ _ _ hu hv => coupled_tail hl hu hv⟩

namespace Hidden

/-- Alternate the two orientations. This makes a full round return to
the original law of target states, without introducing a tag variable. -/
theorem bipartite_noise (μ : Law Ω) (X U a b : Ω → G) (P Q : Law G)
    {m : ℝ} (hm : 1 ≤ m) (hP : ∀ z, 0 < P z → -log (P z) ≤ m)
    (hQ : ∀ z, 0 < Q z → -log (Q z) ≤ m)
    (hstep : ∀ w, 0 < μ w → U w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = P)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = Q)
    (ha' : ∀ w, 0 < μ w → (posterior μ U w).push a = P)
    (hb' : ∀ w, 0 < μ w → (posterior μ U w).push b = Q) :
    ∃ ν : Law G, ν.H ≤ 10^8 * m^2 * (1 + (μ.push U).H) ∧
      4 * risk μ (posterior μ X) U ν ≤ 1/32 := by
  apply find_noise (μ.push U) (fun ν => 4 * risk μ (posterior μ X) U ν) hm
  intro ν
  let τ := advance P Q ν
  have hstep' (w : Ω) (hw : 0 < μ w) : X w - U w = a w - b w := by
    rw [← neg_sub (U w), hstep w hw, neg_sub]
  have h₁ := posterior_drop hm hQ hstep ha hb ν
  have h₂ := posterior_drop hm hP hstep' hb' ha' τ
  refine ⟨advance Q P τ, ?_, ?_⟩
  · have ht : τ.H ≤ ν.H + 2 * m := advance_entropy hP hQ ν
    linarith only [ht, advance_entropy hQ hP τ]
  · change 36 * m * potential (μ.push X) τ + _ ≤ _ at h₁
    linarith only [h₁, h₂, risk_nonneg μ (posterior μ U) X τ]

end Hidden

/-- Bipartite walk with two possibly different label laws. The common
noise works for every coupling with the given two joint marginals. -/
theorem bipartite_coupled (μ : Law Ω) (X Y a b : Ω → G) (P Q : Law G)
    {m : ℝ} (hm : 1 ≤ m) (hP : ∀ z, 0 < P z → -log (P z) ≤ m)
    (hQ : ∀ z, 0 < Q z → -log (Q z) ≤ m)
    (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = P)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = Q)
    (ha' : ∀ w, 0 < μ w → (posterior μ Y w).push a = P)
    (hb' : ∀ w, 0 < μ w → (posterior μ Y w).push b = Q) :
    ∃ ν : Law G, ν.H ≤ 10^8 * m^2 * (1 + (μ.push Y).H) ∧
      ∀ (Δ : Type) [Fintype Δ] (θ : Law Δ) (T U V : Δ → G),
      θ.push (fun w => (T w,U w)) = μ.push (fun w => (X w,Y w)) →
      θ.push (fun w => (T w,V w)) = μ.push (fun w => (X w,Y w)) →
      θ.prob (fun w => 1/2 < tv ν (ν.shift (V w - U w))) ≤ 1/8 := by
  obtain ⟨ν, hc, hl⟩ := bipartite_noise μ X Y a b P Q hm hP hQ hstep ha hb ha' hb'
  exact ⟨ν, hc, fun _ _ _ _ _ _ hu hv => coupled_tail hl hu hv⟩

/-- A coupling presented on the original probability space. -/
theorem bipartite_shift (μ : Law Ω) (X U V a b : Ω → G) (P Q : Law G)
    {m : ℝ} (hm : 1 ≤ m) (hP : ∀ z, 0 < P z → -log (P z) ≤ m)
    (hQ : ∀ z, 0 < Q z → -log (Q z) ≤ m)
    (hstep : ∀ w, 0 < μ w → U w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = P)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = Q)
    (ha' : ∀ w, 0 < μ w → (posterior μ U w).push a = P)
    (hb' : ∀ w, 0 < μ w → (posterior μ U w).push b = Q)
    (hUV : ∀ w, 0 < μ w → (posterior μ X w).push U = (posterior μ X w).push V) :
    ∃ ν : Law G, ν.H ≤ 10^8 * m^2 * (1 + (μ.push U).H) ∧
      μ.prob (fun w => 1/2 < tv ν (ν.shift (V w - U w))) ≤ 1/8 := by
  obtain ⟨ν, hc, hl⟩ := bipartite_noise μ X U a b P Q hm hP hQ hstep ha hb ha' hb'
  exact ⟨ν, hc, by linarith only [tail μ U V ν, loss_risk μ U V ν X hUV, hl]⟩

end LogRank.Interaction
