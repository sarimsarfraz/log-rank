module
public import LogRank.ScaleNumbers.Precision

/-! Correlation relative to the fitting threshold and the number of dictionary elements. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

variable {l X : ℝ} {A : Allowance}

structure FitBudget (s : Stage) (A : Allowance) (p : ℕ)
    (R ε u l X : ℝ) : Prop where
  four : 4 ≤ X
  he : 0 < ε
  he' : ε ≤ 1
  hi : Major ε⁻¹ X
  cap : Major A.P X
  raw : 4 ≤ R
  rawCost : Major R u
  large : 16 ≤ l
  fit : l ≤ X
  keep : 128 + (u+(2*X+2))*s.ξ + s.C*(s.D+p+1+1)/s.ξ ≤ l

def fraction (A : Allowance) (ε : ℝ) := ε/A.P
def correlation (A : Allowance) (ε l : ℝ) := 4*fraction A ε / exp l

namespace FitBudget
variable (g : FitBudget s A p R ε u l X)
include g

lemma pos : 0 < fraction A ε := div_pos g.he (zero_lt_one.trans_le A.hP)

lemma upper : fraction A ε ≤ 1 :=
  (div_le_one (zero_lt_one.trans_le A.hP)).mpr (g.he'.trans A.hP)

lemma lower : 16 ≤ exp l := by linarith only [g.large,add_one_le_exp l]

lemma inv : Major (fraction A ε)⁻¹ (2*X) := by
  rw [fraction,inv_div,two_mul]
  exact g.cap.div g.hi

lemma inv_quarter : Major (fraction A ε/4)⁻¹ (2*X+2) := by
  rw [inv_div,add_comm]
  exact four_major.div g.inv

lemma good : 0 < correlation A ε l :=
  div_pos (mul_pos (by norm_num) g.pos) (exp_pos _)

lemma small : correlation A ε l ≤ fraction A ε/4 := by
  rw [correlation,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ) < 4)]
  linarith only [mul_le_mul_of_nonneg_left g.lower g.pos.le]

lemma inv_corr : Major (correlation A ε l)⁻¹ (3*X) := by
  have hf := g.pos
  have hinv : Major (4*fraction A ε)⁻¹ (2*X) :=
    g.inv.smaller (by positivity) (by gcongr; linarith)
  rw [correlation,inv_div]
  exact ((Major.exp_self l).div hinv).mono (by linarith only [g.fit])

lemma keep_cost : 8*correlation A ε l ≤
    precision s.C s.D R s.ξ (fraction A ε/4) p 1 := by
  have hh := retain (by linarith only [g.pos] : 0 < fraction A ε/4)
    (by linarith only [g.raw] : 0 < R) g.rawCost g.inv_quarter
    (Major.cheap (by norm_num : (0:ℝ) ≤ 128) (by norm_num)) g.keep
  refine le_trans (le_of_eq ?_) hh
  unfold correlation
  ring

lemma size : FitSize A.P (exp l) ε X :=
  ⟨g.four,A.hP,by linarith only [g.lower],g.he,g.cap,(Major.exp_self _).mono g.fit,g.hi⟩

lemma ready (h : Reserves s H) (hx : 3*X ≤ H) :
    WeakPlan.FitReady s A (fraction A ε) (correlation A ε l) ε (exp l) (exp (11*X)) := by
  refine ⟨rfl,?_,by linarith only [g.lower],g.he,g.he',?_,g.size.count_bound.le⟩
  · rw [correlation,mul_div_cancel₀ _ (exp_pos _).ne']
  · have hc := g.size.total s.hk' (by norm_num [base] : 0 ≤ 4*base)
      (show 30*X ≤ log s.K*base by
        linarith only [g.four,hx,h.enough (show s.α ≤ base by linarith only [alpha_rate s,s.hα])])
    rwa [show 4*base+base = 5*base by ring] at hc

end FitBudget

end LogRank.ScaleNumbers
