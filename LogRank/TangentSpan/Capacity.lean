module
public import LogRank.TangentSpan.Storage
public import LogRank.TangentBudget.Margins

/-! A linear budget for the dimensions of each positive grade. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSpan
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

/-- Dimension allowed at grade j after every trial has been made. -/
def limit (K : ℝ) (D j : ℕ) : ℝ := K^((D:ℝ)+1-(j:ℝ)*rate/2)

/-- The addition to the dimension allowed from a single trial. -/
def quota (p : Plan) (K : ℝ) (D j : ℕ) : ℝ := limit K D j / ((p.N:ℝ)*p.T)

/-- Grade zero is present from the beginning. Other spaces grow by one quota per trial. -/
def cap (p : Plan) (K : ℝ) (D l j : ℕ) : ℝ :=
  if j = 0 then limit K D j else (l:ℝ)*quota p K D j

def total (p : Plan) (K : ℝ) (D : ℕ) : ℝ := ((p.n:ℝ)+1) * K^(D+1)

lemma limit_zero (K : ℝ) (D : ℕ) : limit K D 0 = K^(D+1) := by
  simp only [limit,Nat.cast_zero,zero_mul,zero_div,sub_zero]
  exact_mod_cast (Real.rpow_natCast K (D+1))

lemma limit_le (hk : 2 ≤ K) (D j : ℕ) : limit K D j ≤ K^(D+1) := by
  rw [← limit_zero]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hk])
  simp [rate]
  positivity

lemma limit_succ (hk : 2 ≤ K) (D j : ℕ) :
    K^(-rate)*(K^(rate/2)*limit K D j) = limit K D (j+1) := by
  have hp : 0 < K := by linarith
  unfold limit
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  push_cast
  ring

lemma cap_nonneg (p : Plan) (hk : 2 ≤ K) (D l j : ℕ) : 0 ≤ cap p K D l j := by
  have hp : 0 < K := by linarith
  unfold cap quota limit
  split <;> positivity

lemma cap_add (p : Plan) (K : ℝ) (D l j : ℕ) :
    cap p K D l (j+1) + quota p K D (j+1) = cap p K D (l+1) (j+1) := by
  simp [cap,add_mul]

variable (q : Checks p K C₀ C D L₀ L B H J')
include q

lemma trials_pos : 0 < (p.N:ℝ)*p.T :=
  mul_pos (Nat.cast_pos.mpr q.N_pos) (Nat.cast_pos.mpr q.T_pos)

lemma cap_le (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) (j : ℕ) : cap p K D l j ≤ limit K D j := by
  unfold cap
  split
  · exact le_rfl
  unfold quota
  rw [← mul_div_assoc,div_le_iff₀ (trials_pos q),mul_comm]
  have hp : 0 < K := by linarith
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by unfold limit; positivity)

lemma quota_le {E A : Type} [Fintype E] [Fintype A] (hk : 2 ≤ K)
    (he : (Fintype.card E:ℝ) ≤ limit K D j)
    (ha : (p.N:ℝ)*p.T*Fintype.card A ≤ K^(-rate)*(K^(rate/2) * Fintype.card E)) :
    (Fintype.card A:ℝ) ≤ quota p K D (j+1) := by
  have hp : 0 < K := by linarith
  rw [quota,le_div_iff₀ (trials_pos q),mul_comm]
  exact ha.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (Real.rpow_pos_of_pos hp _).le) (Real.rpow_pos_of_pos hp _).le).trans_eq (limit_succ hk D j))

lemma total_sq (hk : 2 ≤ K) : total p K D ^ 2 ≤ K^p.D₀ := by
  have hp : 0 < K := by linarith
  rw [total,mul_pow]
  refine le_trans ?_ q.dimension
  gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) p.n]

lemma total_le (hk : 2 ≤ K) : total p K D ≤ K^p.D₀ := by
  have hu : 1 ≤ total p K D :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by linarith only [hk]))
  exact (le_self_pow₀ hu (by decide : 2 ≠ 0)).trans (total_sq q hk)

lemma grade_le (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) (j : ℕ) : cap p K D l j ≤ K^p.D₀ := by
  have hp : 0 < K := by linarith
  exact (cap_le q hk hl j).trans ((limit_le hk D j).trans
    ((le_mul_of_one_le_left (by positivity : 0 ≤ K^(D+1))
      (by simp : 1 ≤ (p.n:ℝ)+1)).trans (total_le q hk)))

end LogRank.TangentSpan
