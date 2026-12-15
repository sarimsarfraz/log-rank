module
public import LogRank.Capacity
public import LogRank.Agreement
public import LogRank.Swap
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# A hypothetical sequence of counterexamples

An ultrafilter extending the cofinite filter handles the successive
subsequences of the qualitative argument. The underlying sample spaces and
their laws may vary with the index. The set of coordinate positions of any
one experiment remains fixed.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset

namespace LogRank.Closure

abbrev U := hyperfilter ℕ

def error (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

structure Sample (d i : ℕ) where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  p : A → ℝ
  S : Finset A
  K : ℝ
  σ : A → ℂ
  W : A → A → A → A → ℝ
  law : IsLaw p
  supp : ∀ x, x ∈ S ↔ p x ≠ 0
  scale : (i:ℝ) + 2 ≤ K
  size : (S.card : ℝ) ≤ K ^ d
  flat : NoFold p S K
  small : ∀ x, p x ^ 2 ≤ error i
  swap : Swap p σ W (error i)

attribute [instance] Sample.fin Sample.add

structure Model where
  d : ℕ
  hd : 1 ≤ d
  atIndex : ∀ i, Sample d i

lemma model_of_failure (h : ¬ InverseTheorem) : Nonempty Model := by
  unfold InverseTheorem at h
  push Not at h
  obtain ⟨d, hd, h⟩ := h
  have hi (i : ℕ) : Nonempty (Sample d i) := by
    have hε : 0 < error i := by unfold error; positivity
    obtain ⟨K, hk, A, aF, aG, a, S, hs, hsupp, hsize, hflat, hsmall⟩ :=
      h ((i:ℝ) + 2) (error i) (by linarith [(i.cast_nonneg (α := ℝ))]) hε
    obtain ⟨hp, σ, W, hw⟩ := swap_theorem A a (error i) hs hsmall.le
    exact ⟨{ A := A, p := fun s => ‖a s‖, K := K, S := S, σ := σ, W := W
             law := ⟨fun s => norm_nonneg _, hs⟩
             supp := fun x => (hsupp x).trans norm_ne_zero_iff.symm
             scale := hk, size := hsize, flat := hflat, small := hp, swap := hw }⟩
  exact ⟨⟨d, hd, fun i => Classical.choice (hi i)⟩⟩

abbrev Model.A (X : Model) (i : ℕ) := (X.atIndex i).A
abbrev Model.p (X : Model) (i : ℕ) := (X.atIndex i).p
abbrev Model.σ (X : Model) (i : ℕ) := (X.atIndex i).σ

lemma eventually_large_K (X : Model) (L : ℝ) : ∀ᶠ i in U, L < (X.atIndex i).K := by
  obtain ⟨n, hn⟩ := exists_nat_gt L
  filter_upwards [(eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop] with i hi
  linarith [(X.atIndex i).scale, Nat.cast_le (α := ℝ) |>.mpr hi]

lemma eventually_small_error {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in U, error i < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  filter_upwards [(eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop] with i hi
  unfold error
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < i + 1)).mpr
  have hi' : 1 / ε < (i:ℝ) := hn.trans_le (by exact_mod_cast hi)
  linarith [(div_lt_iff₀ hε).mp hi']

/-- Choice of a witness which can depend on the sequence parameter. -/
lemma late_choice {B : ℕ → Type*} [∀ i, Nonempty (B i)] {P : ∀ i, B i → Prop}
    (h : ∀ᶠ i in U, ∃ z, P i z) : ∃ z : ∀ i, B i, ∀ᶠ i in U, P i (z i) := by
  have hh (i : ℕ) : ∃ z : B i, (∃ y, P i y) → P i z := by
    by_cases hx : ∃ y, P i y
    · exact ⟨_, fun _ => hx.choose_spec⟩
    · exact ⟨Classical.arbitrary _, fun he => (hx he).elim⟩
  choose z hz using hh
  exact ⟨z, h.mono hz⟩

abbrev Input (X : Model) (I : Type) (i : ℕ) := I → X.A i
abbrev Event (X : Model) (I : Type) := ∀ i, Input X I i → Prop
abbrev Label (X : Model) (I : Type) := ∀ i, Input X I i → X.A i

end LogRank.Closure
