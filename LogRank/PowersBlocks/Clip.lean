module
public import LogRank.PowersBlocks.Parameters

/-! Clip a nonnegative log likelihood to a finite measurement alphabet. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

abbrev Outcome (U : ℝ) := Fin (⌊U/8⌋₊+1)

def clip (U x : ℝ) : Outcome U :=
  ⟨min ⌊x⌋₊ ⌊U/8⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

def score {U : ℝ} (l : Outcome U) := (l.val:ℝ)

def reference {U : ℝ} (l : Outcome U) := 4*exp (-score l)

variable {x : ℝ}

lemma score_bound (hU : 0 ≤ U) (l : Outcome U) : score l ≤ U/8 :=
  (Nat.cast_le.mpr (Nat.le_of_lt_succ l.isLt)).trans (Nat.floor_le (by positivity))

lemma clip_pos (hl : clip U x ≠ 0) : 0 < x ∧ score (clip U x) ≤ x := by
  have hp : 0 < x := by
    by_contra! hh
    apply hl
    apply Fin.ext
    simp [clip,Nat.floor_eq_zero.mpr (show x < 1 by linarith only [hh])]
  exact ⟨hp,(Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hp.le)⟩

lemma clip_upper (hU : 1000 ≤ U) (hd : 1 ≤ d) (hx : x ≤ 2*d*U) :
    x ≤ 32*d*score (clip U x) + 1 := by
  unfold score clip
  dsimp only
  rcases le_total ⌊x⌋₊ ⌊U/8⌋₊ with hh|hh
  · rw [min_eq_left hh]
    have h : 1 ≤ 32*d := by linarith only [hd]
    exact (Nat.lt_floor_add_one x).le.trans
      (add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) h) le_rfl)
  rw [min_eq_right hh]
  have h : U ≤ 16*(⌊U/8⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one (U/8),hU]
  linarith only [hx,mul_le_mul_of_nonneg_left h (by linarith only [hd] : 0 ≤ d)]

lemma outcome_size (hU : 1000 ≤ U) :
    0 < Fintype.card (Outcome U) ∧ log (Fintype.card (Outcome U):ℝ) ≤ U/8 := by
  rw [Fintype.card_fin]
  have h : 0 ≤ U/8 := by linarith only [hU]
  exact ⟨Nat.succ_pos _,by
    rw [Nat.cast_succ]
    linarith only [Nat.floor_le h,
      log_le_sub_one_of_pos (by positivity : (0:ℝ)< ⌊U/8⌋₊ + 1)]⟩

lemma clip_lower {r v u : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hu : 0 < u)
    {l : Outcome U} (hl : l ≠ 0) (he : clip U (log (r*v/u)) = l) :
    1 ≤ r * exp (-score l) / u * v := by
  have hb := clip_pos (show clip U (log (r*v/u)) ≠ 0 by rwa [he])
  rw [he] at hb
  have h : 0 < v := hv.lt_of_ne fun hh => by
    have hp := hb.1
    rw [← hh,mul_zero,zero_div,log_zero] at hp
    exact lt_irrefl _ hp
  have hc := (le_log_iff_exp_le (by positivity : 0 < r*v/u)).mp hb.2
  rw [exp_neg,show r * (exp (score l))⁻¹ / u * v = (r*v/u) / exp (score l) by ring]
  exact (one_le_div (exp_pos _)).mpr hc

end LogRank.PowersBlocks
