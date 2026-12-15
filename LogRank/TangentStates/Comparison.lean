module
public import LogRank.TangentStates.Price
public import LogRank.TangentStates.Run

/-! The two-state estimate with polynomial dependence on the dimension exponent. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

def Bounds.plan {D L s t E α : ℝ} {m : ℕ} (h : Bounds D L s t E m) (ht : t*α = 100*s) :
    Plan (exp L) (D*L) (exp t) α m where
  K := exp (L/4)
  Γ := exp (500*s)
  τ := exp (-200*s)
  ε := exp (-E)
  δ := exp (-500*s)
  r := exp (-t/2)
  n := copies s
  J := scales L s
  hp := exp_pos _
  hg := exp_pos _
  ht := exp_pos _
  he := exp_pos _
  he' := exp_le_one_iff.mpr (neg_nonpos.mpr h.epos.le)
  hd := exp_pos _
  hr := exp_pos _
  hn := npos
  hn' := h.copies_big
  signal := by
    rw [rpow_def_of_pos (exp_pos _),log_exp,mul_neg,ht,← neg_mul]
    exact h.signal
  cost := h.cost
  shift := h.shift
  error := h.error
  reference := h.reference
  excess := h.excess

theorem comparison : Comparison := by
  intro X ι κ _ _ _ _ _ μ a b D k M m hd hk hm hl hι hκ hc h₁ h₂
  have hk' : 0 < k := by linarith
  have hM : 0 < M := lt_of_lt_of_le (by positivity) h₁
  have p := (bounds hd hk hm hl h₁ h₂).plan (α := rate D) (by unfold rate; ring)
  rw [exp_log hk',exp_log hM] at p
  refine p.run a b hm ?_ ?_ hc
  · have hx := log_le_log (Nat.cast_pos.mpr
      (a.ensemble.state.rank_pos.trans_le (rank_le_card_width _))) hι
    rwa [log_rpow hk'] at hx
  · have hx := log_le_log (Nat.cast_pos.mpr
      (b.ensemble.state.rank_pos.trans_le (rank_le_card_width _))) hκ
    rw [log_rpow hk',mul_comm D (m:ℝ),mul_assoc] at hx
    exact hx

end LogRank.TangentStates
