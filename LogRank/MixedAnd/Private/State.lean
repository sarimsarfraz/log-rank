module
public import LogRank.MixedAnd.Private.Residual
public import LogRank.MixedAnd.Messages

/-!
# Privately specified polynomials on a public rectangle

Each column has its own real coefficients and a private decoding
function. The range bound applies separately below each allowed
input. A restriction can drop terms that are identically inactive,
or force a set of coordinates known to occur in every surviving row.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd.Private
open Finset MixedSampling Fractional
open scoped Classical

variable {I X Y : Type} [DecidableEq I]

structure State (q : ℕ) (P : X → Finset I) (f : X → Y → Bool) where
  U : Finset X
  V : Finset Y
  S : Finset (Finset I)
  c : Y → Finset I → ℝ
  b : Y → ℝ
  decode : Y → ℝ → Bool
  bounded : ∀ x ∈ U, ∀ y ∈ V, ∃ R : Finset ℝ, R.card ≤ q ∧
    ∀ Z ⊆ P x, value S (c y) (b y) Z ∈ R
  out : ∀ x ∈ U, ∀ y ∈ V, f x y = decode y (value S (c y) (b y) (P x))

def missing (S : Finset (Finset I)) (U : Finset X) (L : Finset I → X → Prop) :=
  S.filter fun s => ∀ x ∈ U, ¬ L s x

omit [DecidableEq I] in
lemma mem_missing {S : Finset (Finset I)} {U : Finset X} {L : Finset I → X → Prop}
    {s : Finset I} : s ∈ missing S U L ↔ s ∈ S ∧ ∀ x ∈ U, ¬ L s x := mem_filter

omit [DecidableEq I] in
lemma missing_le (S : Finset (Finset I)) (U : Finset X) (L : Finset I → X → Prop) :
    missing S U L ⊆ S := filter_subset ..

namespace State
variable {q C : ℕ} {P : X → Finset I} {f : X → Y → Bool}
  (N : State q P f) {U : Finset X} {V : Finset Y}

lemma trim_value {S : Finset (Finset I)} (hs : S ⊆ N.S)
    (h : ∀ x ∈ U, ∀ y ∈ V, ∀ s ∈ N.S, s ⊆ P x → N.c y s ≠ 0 → s ∈ S)
    {x : X} (hx : x ∈ U) {y : Y} (hy : y ∈ V) (Z : Finset I) (hz : Z ⊆ P x) :
    value S (N.c y) (N.b y) Z = value N.S (N.c y) (N.b y) Z := by
  unfold value
  congr 1
  apply sum_subset (filter_subset_filter _ hs)
  intro s ht hn
  obtain ⟨hs,hz'⟩ := mem_filter.mp ht
  by_contra he
  exact hn (mem_filter.mpr ⟨h x hx y hy s hs (hz'.trans hz) he,hz'⟩)

def trim (hu : U ⊆ N.U) (hv : V ⊆ N.V) {S : Finset (Finset I)} (hs : S ⊆ N.S)
    (h : ∀ x ∈ U, ∀ y ∈ V, ∀ s ∈ N.S, s ⊆ P x → N.c y s ≠ 0 → s ∈ S) :
    State q P f :=
  { N with
    U := U
    V := V
    S := S
    bounded := by
      intro x hx y hy
      obtain ⟨R,hr,hv⟩ := N.bounded x (hu hx) y (hv hy)
      exact ⟨R,hr,fun Z hz => by rw [N.trim_value hs h hx hy Z hz]; exact hv _ hz⟩
    out := by
      intro x hx y hy
      rw [N.trim_value hs h hx hy _ Subset.rfl]
      exact N.out x (hu hx) y (hv hy) }

def force (hu : U ⊆ N.U) {W : Finset I} (hw : ∀ x ∈ U, W ⊆ P x) : State q P f :=
  { N with
    U := U
    S := residual N.S W
    c := fun y => coeff N.S W (N.c y)
    b := fun y => value N.S (N.c y) (N.b y) W
    bounded := by
      intro x hx y hy
      obtain ⟨R,hr,hv⟩ := N.bounded x (hu hx) y hy
      refine ⟨R,hr,fun Z hz => ?_⟩
      rw [← shifted]
      exact hv _ (union_subset (hw _ hx) hz)
    out := by
      intro x hx y hy
      rw [← shifted,union_eq_right.mpr (hw x hx)]
      exact N.out x (hu hx) y hy }

def bigL (C : ℕ) (U : Finset X) :=
  C * (missing N.S U (fun s x => s ⊆ P x)).card < N.S.card ∧
    ∀ W, (∀ x ∈ U, W ⊆ P x) →
      C * N.S.card < C * (residual N.S W).card + N.S.card

def bigR (C : ℕ) (V : Finset Y) :=
  C * (missing N.S V (fun s y => N.c y s ≠ 0)).card < N.S.card

private lemma trim_bound {S : Finset (Finset I)} (hs : S ⊆ N.S)
    (h : N.S.card ≤ C * S.card) :
    C * (N.S \ S).card + N.S.card ≤ C * N.S.card := by
  rw [← card_sdiff_add_card_eq_card hs] at h ⊢
  rw [mul_add]
  omega

lemma smaller_left (hu : U ⊆ N.U) (hl : ¬N.bigL C U) :
    ∃ M : State q P f, M.U = U ∧ M.V = N.V ∧ C * M.S.card + N.S.card ≤ C * N.S.card := by
  unfold bigL at hl
  push Not at hl
  by_cases h : C * (missing N.S U (fun s x => s ⊆ P x)).card < N.S.card
  · obtain ⟨W,hw,hn⟩ := hl h
    exact ⟨N.force hu hw,rfl,rfl,hn⟩
  let B := missing N.S U (fun s x => s ⊆ P x)
  refine ⟨N.trim hu Subset.rfl (S := N.S \ B) sdiff_subset ?_,rfl,rfl,
    N.trim_bound (missing_le ..) (le_of_not_gt h)⟩
  intro x hx y _ s hs hp _
  exact mem_sdiff.mpr ⟨hs,fun hn => (mem_missing.mp hn).2 x hx hp⟩

lemma smaller_right (hv : V ⊆ N.V) (hl : ¬N.bigR C V) :
    ∃ M : State q P f, M.U = N.U ∧ M.V = V ∧ C * M.S.card + N.S.card ≤ C * N.S.card := by
  let B := missing N.S V (fun s y => N.c y s ≠ 0)
  refine ⟨N.trim Subset.rfl hv (S := N.S \ B) sdiff_subset ?_,rfl,rfl,
    N.trim_bound (missing_le ..) (le_of_not_gt hl)⟩
  intro x _ y hy s hs _ hn
  exact mem_sdiff.mpr ⟨hs,fun hb => (mem_missing.mp hb).2 y hy hn⟩

lemma finish (h : N.S.card = 0) : On f N.U N.V 1 := by
  refine ⟨_,.bob (fun y => N.decode y (N.b y)) (fun v _ _ => v) 0
    (fun v => .leaf v _),fun x hx y hy => ?_⟩
  simpa [value,card_eq_zero.mp h] using (N.out x hx y hy).symm

end State
end LogRank.MixedAnd.Private
