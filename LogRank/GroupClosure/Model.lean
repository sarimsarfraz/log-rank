module
public import LogRank.GroupEntropy
public import LogRank.GroupFourier.Features
public import LogRank.GroupParent
public import LogRank.Agreement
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

namespace LogRank.GroupClosure

abbrev U := hyperfilter ℕ

def error (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

structure Sample (d i : ℕ) where
  G : Type
  A : Type
  [grp : Group G]
  [finG : Fintype G]
  [fin : Fintype A]
  P : GroupEntropy.Table G A
  p : A → ℝ
  S : Finset A
  K : ℝ
  B : ℝ
  law : IsLaw p
  supp : ∀ x, x ∈ S ↔ p x ≠ 0
  scale : (i:ℝ) + 2 ≤ K
  hB : 0 ≤ B
  size : (∑ a ∈ S, P.dim a : ℕ) ≤ K^d
  images : P.SmallImages S B
  flat : P.NoFold p S K B
  small : ∀ x, p x ≤ error i

attribute [instance] Sample.fin Sample.grp Sample.finG

instance {d i : ℕ} (s : Sample d i) : Nonempty s.A := ⟨s.P.triv⟩

lemma Sample.one_le {d i : ℕ} (s : Sample d i) : 1 ≤ s.K :=
  le_trans (by linarith [Nat.cast_nonneg (α := ℝ) i]) s.scale

lemma Sample.K_pos {d i : ℕ} (s : Sample d i) : 0 < s.K :=
  zero_lt_one.trans_le s.one_le

structure Model where
  d : ℕ
  hd : 1 ≤ d
  atIndex : ∀ i, Sample d i

abbrev Model.G (X : Model) (i : ℕ) := (X.atIndex i).G
abbrev Model.A (X : Model) (i : ℕ) := (X.atIndex i).A
abbrev Model.p (X : Model) (i : ℕ) := (X.atIndex i).p
abbrev Model.P (X : Model) (i : ℕ) := (X.atIndex i).P
abbrev Model.key (X : Model) (i : ℕ) := (X.P i).key
abbrev Model.theta (X : Model) (i : ℕ) := (X.P i).theta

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

end LogRank.GroupClosure
