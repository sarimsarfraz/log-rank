module
public import LogRank.SongOverlap.Scales

/-! The potential, the active scale, and the stopping rule. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram.Ridge
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
  {D : Mat ι} {t : ℝ} {j : ℕ}

local notation "d₀" => Fintype.card ι
local notation "l₀" => levels (Fintype.card ι)

def slice (J : X → ℝ → Matrix X ι ℝ) (t : ℝ) (j : ℕ) (i : X) :=
  J i (atLevel d₀ t j)

def effect (J : X → ℝ → Matrix X ι ℝ) (t : ℝ) (h : D.PosDef) (j : ℕ) (i : X) :=
  eff (width d₀ j) (info h (slice J t j i))

def mean (J : X → ℝ → Matrix X ι ℝ) (t : ℝ) (p : Law X) (h : D.PosDef) (j : ℕ) :=
  p.E fun i => (effect J t h j i).trace

def charge (J : X → ℝ → Matrix X ι ℝ) (t : ℝ) (D : Mat ι) (j : ℕ) (i : X) :=
  dyadic D (slice J t j i) (steps d₀) (width d₀ j)

def rowValue (J : X → ℝ → Matrix X ι ℝ) (t : ℝ) (D : Mat ι) (i : X) :=
  ∑ j ∈ range (l₀+1), wt j * charge J t D j i

def potential (J : X → ℝ → Matrix X ι ℝ) (t : ℝ) (p : Law X) (D : Mat ι) :=
  p.E (rowValue J t D)

variable {J : X → ℝ → Matrix X ι ℝ} {p : Law X}

omit [DecidableEq X] in
lemma effect_psd (hd : 0 < d₀) (h : D.PosDef) (i : X) : (effect J t h j i).PosSemidef :=
  eff_psd (width_pos hd _) (info_psd _ _)

omit [DecidableEq X] in
lemma mean_le (hd : 0 < d₀) (h : D.PosDef) : mean J t p h j ≤ d₀ := by
  refine p.E_le_of_forall_le fun i _ => ?_
  rw [← Matrix.trace_one (R := ℝ)]
  exact (eff_small (width_pos hd _) (info_psd _ _)).trace_le

lemma potential_nn (hd : 0 < d₀) (h : D.PosDef) : 0 ≤ potential J t p D := by
  refine p.E_nonneg fun i => sum_nonneg fun j _ => mul_nonneg (wt_pos j).le ?_
  exact (effect_psd (J := J) (j := j) (t := t) hd h i).trace_nonneg.trans
    (dyadic_bounds h _ _ (width_pos hd _)).1

lemma potential_cap (hd : 0 < d₀) (h : D.PosDef) {r : ℝ}
    (hm : ∀ j ≤ l₀, wt j * mean J t p h j ≤ r) :
    potential J t p D ≤ ((l₀:ℝ)+1)*((steps d₀:ℝ)+2)*r := by
  unfold potential rowValue
  rw [Law.E_sum_finset]
  calc
    _ ≤ ∑ _j ∈ range (l₀+1), ((steps d₀:ℝ)+2)*r := by
      refine sum_le_sum fun j hj => ?_
      rw [Law.E_mul_left]
      have h₀ := p.E_mono (fun i _ => (dyadic_bounds h (slice J t j i) (steps d₀)
        (width_pos hd j)).2)
      rw [Law.E_mul_left] at h₀
      refine (mul_le_mul_of_nonneg_left h₀ (wt_pos j).le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hm j (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_assoc]

lemma potential_base (hd : 0 < d₀) (J : X → ℝ → Matrix X ι ℝ) (t : ℝ) (p : Law X) :
    potential J t p 1 ≤ 10^9 * (d₀:ℝ) * log (2*(d₀:ℝ))^2 := by
  have h : (1 : Mat ι).PosDef := PosDef.one
  have hm (j : ℕ) (_ : j ≤ l₀) : wt j * mean J t p h j ≤ d₀ := by
    calc
      _ ≤ wt j * (d₀:ℝ) := mul_le_mul_of_nonneg_left (mean_le hd h) (wt_pos j).le
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (wt_le_one _)
  refine (potential_cap hd h hm).trans ?_
  rw [mul_right_comm (10^9:ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith [cost_bound hd,sq_nonneg (log (2*(d₀:ℝ)))]

omit [DecidableEq X] in
lemma active (hd : 0 < d₀) (h : D.PosDef) (ha : p.prob (Ready J t D) < 1/2) :
    1/4 < mean J t p h 0 := by
  have hx (i : X) : 1/2 - (1/2) * (if Ready J t D i then 1 else 0) ≤
      (effect J t h 0 i).trace := by
    split
    · norm_num
      exact (effect_psd hd h _).trace_nonneg
    · rename_i hi
      norm_num
      by_contra! ht
      apply hi
      have hr := ready_of_trace (width_pos hd 0) (info_psd h (slice J t 0 i)) ht.le
      simpa only [Ready,slice,at_zero,width_zero] using ready_transfer h hr
  have he := p.E_mono (fun i _ => hx i)
  rw [Law.E_sub,Law.E_const,Law.E_mul_left,← Law.prob_E] at he
  unfold mean
  linarith

lemma peak (hd : 0 < d₀) (h : D.PosDef) (ha : p.prob (Ready J t D) < 1/2) :
    ∃ j < l₀, mean J t p h (j+1) ≤ 2 * mean J t p h j ∧
      (1 + potential J t p D)/(10^9 * log (2*(d₀:ℝ))^2) ≤ wt j * (mean J t p h j/16) := by
  obtain ⟨j,hj,hm⟩ := exists_max_image (range (l₀+1))
    (fun j => wt j * mean J t p h j) ⟨0,by simp⟩
  let r := wt j * mean J t p h j
  have hmax (k) (hk : k ≤ l₀) : wt k * mean J t p h k ≤ r :=
    hm k (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hr : 1/4 < r := by
    have h₀ := hmax 0 (Nat.zero_le _)
    rw [wt_zero,one_mul] at h₀
    exact (active hd h ha).trans_le h₀
  have hj' : j < l₀ := by
    refine lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) fun hj₀ => ?_
    have hu : r ≤ wt j * (d₀:ℝ) := mul_le_mul_of_nonneg_left (mean_le hd h) (wt_pos j).le
    rw [hj₀] at hu
    exact (not_le_of_gt hr) (hu.trans (wt_last _))
  refine ⟨j,hj',?_,?_⟩
  · have hn := hmax (j+1) (Nat.succ_le_of_lt hj')
    rw [wt_succ] at hn
    unfold r at hn
    apply le_of_mul_le_mul_left _ (wt_pos j)
    linarith
  · have hc := potential_cap hd h hmax
    have hr' : 0 ≤ r := by linarith
    have hl : 0 < log (2*(d₀:ℝ)) := by linarith [log_lo hd]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    change _ ≤ r/16 * _
    linarith only [hc,hr,mul_le_mul_of_nonneg_right (cost_bound hd) hr']

end LogRank.SongZhang.Gram.Ridge
