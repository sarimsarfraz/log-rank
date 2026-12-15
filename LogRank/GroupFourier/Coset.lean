module
public import LogRank.GroupFourier.Bias
public import LogRank.UnitaryBasis

/-!
# Inexpensive constant cosets at bounded weight

Nested left cosets lift to a left coset of a subgroup of the initial
group. We add exact logarithms of indices and round only once.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Finset Real
namespace LogRank.GroupBranch

open GroupEntropy GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A]

def ConstantCoset (f : G → Bool) (b : ℝ) : Prop :=
  ∃ (g : G) (H : Subgroup G), (∀ x : H, f (g * x) = f g) ∧ bits H.index ≤ b

variable {f : G → Bool} {b b' : ℝ}

omit [Fintype G] in
lemma ConstantCoset.mono (h : ConstantCoset f b) (hb : b ≤ b') :
    ConstantCoset f b' := by
  obtain ⟨g,H,hg,hh⟩ := h
  exact ⟨g,H,hg,hh.trans hb⟩

omit [Fintype G] in
lemma ConstantCoset.of_constant (h : ∀ g, f g = f 1) (hb : 0 ≤ b) :
    ConstantCoset f b := by
  refine ⟨1, ⊤, fun x => h _, ?_⟩
  simpa [bits]

lemma ConstantCoset.prepend (H : Subgroup G) (u : G)
    (h : ConstantCoset (slice f H u) b) : ConstantCoset f (bits H.index + b) := by
  obtain ⟨g,K,hg,hb⟩ := h
  refine ⟨u * g, K.map H.subtype, ?_, ?_⟩
  · intro x
    obtain ⟨y,hy,he⟩ := x.property
    change (y:G) = x at he
    rw [← he, mul_assoc]
    exact hg ⟨y,hy⟩
  have hK : 0 < (K.index : ℝ) := Nat.cast_pos.mpr Subgroup.index_pos
  have hH : 0 < (H.index : ℝ) := Nat.cast_pos.mpr Subgroup.index_pos
  rw [Subgroup.index_map_subtype, bits, Nat.cast_mul, log_mul hK.ne' hH.ne', add_div, add_comm]
  exact add_le_add le_rfl hb

lemma slice_images (P : Table G A) {f : G → Bool} {B : ℝ}
    (hi : P.SmallImages (P.active (value f)) B) (H : Subgroup G) (g : G) :
    (unitaryTable H).SmallImages ((unitaryTable H).active (value (slice f H g))) B := by
  rw [slice_value]
  exact P.images_cut (unitaryTable H) _ _ hi

open Bounded (gap)

lemma gap_pos {R : ℕ} (hr : (productMatrix f).rank ≤ R) (hn : ¬ ∀ g, f g = f 1) :
    0 < gap f := pos_of_mul_pos_right (zero_lt_one.trans_le (gap_lower hr hn)) (by positivity)

theorem low_aux {B C : ℝ} (hb : 0 ≤ B) (hc : 1 ≤ C) (R n : ℕ) :
    ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] (P : Table G A) (f : G → Bool),
      P.SmallImages (P.active (value f)) B → (productMatrix f).rank ≤ R →
      P.magnitude (value f) ≤ C →
      ((¬ ∀ g, f g = f 1) → C * log (((R:ℝ) + 1) * gap f) < n) →
      ConstantCoset f (B * n) := by
  induction n with
  | zero =>
    intro G A _ _ _ P f _ hr _ hn
    apply ConstantCoset.of_constant _ (by simp)
    by_contra h
    have hh := hn h
    rw [Nat.cast_zero] at hh
    exact hh.not_ge (mul_nonneg (zero_le_one.trans hc) (log_nonneg (gap_lower hr h)))
  | succ n ih =>
    intro G A _ _ _ P f hi hr hl hn
    by_cases h : ∀ g, f g = f 1
    · exact .of_constant h (by positivity)
    obtain ⟨a,ha,g,hg⟩ := P.bias_step f hl
    let H := (P.rep a).ker
    let F := slice f H g
    have hr' : (productMatrix F).rank ≤ R := (slice_rank f H g).trans hr
    have hl' : (unitaryTable H).magnitude (value F) ≤ C := by
      rw [show F = slice f H g from rfl, slice_value]
      exact (P.magnitude_cut _ _ _ _).trans hl
    have hn' (h' : ¬ ∀ x, F x = F 1) : C * log (((R:ℝ) + 1) * gap F) < n := by
      have he := Bounded.log_drop (gap_pos hr h) (gap_pos hr' h')
        (by positivity : 0 < (R:ℝ) + 1) hc hg
      have hh := hn h
      rw [Nat.cast_succ] at hh
      linarith only [he,hh]
    have hnew := ih H _ (unitaryTable H) F (slice_images P hi H g) hr' hl' hn'
    have hcost : bits H.index ≤ B := (P.imageSize_eq a) ▸ hi a ha
    refine (ConstantCoset.prepend H g hnew).mono ?_
    rw [Nat.cast_succ]
    linarith only [hcost]

theorem low (P : Table G A) (f : G → Bool) {R : ℕ} {B C : ℝ}
    (hb : 0 ≤ B) (hc : 1 ≤ C) (hi : P.SmallImages (P.active (value f)) B)
    (hr : (productMatrix f).rank ≤ R) (hl : P.magnitude (value f) ≤ C) :
    ConstantCoset f (B * (C * log ((R:ℝ) + 1) + 1)) := by
  let n := ⌊C * log ((R:ℝ) + 1)⌋₊ + 1
  have hlog : 0 ≤ C * log ((R:ℝ) + 1) :=
    mul_nonneg (zero_le_one.trans hc) (log_nonneg (by simp))
  have hn (h : ¬ ∀ g, f g = f 1) : C * log (((R:ℝ) + 1) * gap f) < n := by
    have hg := gap_pos hr h
    have he := log_le_log (by positivity) (mul_le_of_le_one_right
      (show 0 ≤ (R:ℝ) + 1 by positivity) (gap_le_one f))
    unfold n
    rw [Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left he (zero_le_one.trans hc)).trans_lt (Nat.lt_floor_add_one _)
  refine (low_aux hb hc R n G A P f hi hr hl hn).mono (mul_le_mul_of_nonneg_left ?_ hb)
  unfold n
  rw [Nat.cast_succ]
  exact add_le_add (Nat.floor_le hlog) le_rfl

end LogRank.GroupBranch
