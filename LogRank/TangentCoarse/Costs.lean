module
public import LogRank.TangentCoarse.Program
public import LogRank.TangentCoarse.Optimize

/-!
# Bounds for composing the backwards tests
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
namespace Plan
variable {t : Tools} (p : Plan t)

def normalizer := 2 + (lowerScale p.K p.D p.δ)⁻¹
def jump := p.normalizer * (2+p.penalty₀^2)
def complexity := p.jump*(1 + stepCost p.D p.R)
def amp (d : ℕ) := 2*p.jump^(d+1)
def measure (d : ℕ) := 4*p.complexity^(d+1)
def top := p.amp (levels p.D)
def M := p.measure (levels p.D) + (levels p.D:ℝ) + 2
def T := testBound p.K p.D p.M p.β t.N
def charge := 1/(1000*((levels p.D:ℝ)+1))
def credit (d : ℕ) := 0.04 - d*(2*p.charge)

lemma normalizer_ge : 2 ≤ p.normalizer :=
  le_add_of_nonneg_right (inv_nonneg.mpr (lowerScale_pos p.hk p.hd p.hδ).le)

lemma normalizer_one : 1 ≤ p.normalizer := by linarith only [p.normalizer_ge]

lemma jump_ge : p.normalizer ≤ p.jump :=
  le_mul_of_one_le_right (zero_le_one.trans p.normalizer_one)
    (by linarith only [sq_nonneg p.penalty₀])

lemma jump_one : 1 ≤ p.jump := p.normalizer_one.trans p.jump_ge

lemma step_nn : 0 ≤ stepCost p.D p.R := by
  unfold stepCost
  exact Even.pow_nonneg (by decide) _

lemma complexity_ge : p.jump ≤ p.complexity :=
  le_mul_of_one_le_right (zero_le_one.trans p.jump_one) (le_add_of_nonneg_right p.step_nn)

lemma complexity_one : 1 ≤ p.complexity := p.jump_one.trans p.complexity_ge

lemma amp_ge (d : ℕ) : 1 ≤ p.amp d :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.jump_one)

lemma measure_ge (d : ℕ) : 1 ≤ p.measure d :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.complexity_one)

lemma amp_zero : 2*p.normalizer ≤ p.amp 0 := by
  simpa [amp] using mul_le_mul_of_nonneg_left p.jump_ge (by norm_num : (0:ℝ) ≤ 2)

lemma measure_zero : 4*p.normalizer ≤ p.measure 0 := by
  simpa [measure] using mul_le_mul_of_nonneg_left (p.jump_ge.trans p.complexity_ge)
    (by norm_num : (0:ℝ) ≤ 4)

lemma amp_le {d : ℕ} (hd : d ≤ levels p.D) : p.amp d ≤ p.top :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.jump_one (Nat.succ_le_succ hd)) (by norm_num)

lemma measure_le {d : ℕ} (hd : d ≤ levels p.D) : p.measure d ≤ p.M := by
  have hh : p.measure d ≤ p.measure (levels p.D) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.complexity_one (Nat.succ_le_succ hd))
      (by norm_num)
  unfold M
  linarith only [hh,Nat.cast_nonneg (α := ℝ) (levels p.D)]

lemma M_two : 2 ≤ p.M := by
  unfold M
  linarith only [p.measure_ge (levels p.D),Nat.cast_nonneg (α := ℝ) (levels p.D)]

lemma top_one : 1 ≤ p.top := p.amp_ge _

lemma amp_step (d : ℕ) : p.normalizer * (p.penalty₀^2 * p.amp d) ≤ p.amp (d+1) := by
  rw [← mul_assoc]
  have hn := zero_le_one.trans p.normalizer_one
  have hh : p.normalizer*p.penalty₀^2 ≤ p.jump :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) hn
  refine (mul_le_mul_of_nonneg_right hh (zero_le_one.trans (p.amp_ge d))).trans_eq ?_
  rw [amp,amp,pow_succ p.jump (d+1)]
  ring

lemma old_le {d : ℕ} (hd : d+1 ≤ levels p.D) : p.penalty₀^2*p.amp d ≤ p.top :=
  (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (zero_le_one.trans (p.amp_ge d)))
    p.normalizer_one).trans ((p.amp_step d).trans (p.amp_le hd))

lemma measure_step (d : ℕ) :
    p.normalizer*(stepCost p.D p.R*p.measure d) ≤ p.measure (d+1) := by
  rw [← mul_assoc]
  have hh : p.normalizer*stepCost p.D p.R ≤ p.complexity :=
    mul_le_mul p.jump_ge (le_add_of_nonneg_left zero_le_one)
      p.step_nn (zero_le_one.trans p.jump_one)
  refine (mul_le_mul_of_nonneg_right hh (zero_le_one.trans (p.measure_ge d))).trans_eq ?_
  rw [measure,measure,pow_succ p.complexity (d+1)]
  ring

lemma aux_le (d : ℕ) : stepCost p.D p.R*p.measure d ≤ p.measure (d+1) :=
  (le_mul_of_one_le_left (mul_nonneg p.step_nn (zero_le_one.trans (p.measure_ge d)))
    p.normalizer_one).trans (p.measure_step d)

lemma previous_le (d : ℕ) : p.measure d ≤ p.measure (d+1) :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.complexity_one (Nat.le_succ _)) (by norm_num)

lemma charge_pos : 0 < p.charge := by unfold charge; positivity

lemma charge_le : p.charge ≤ 0.001 := by
  rw [charge,div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) (levels p.D)]

lemma credit_le {d : ℕ} (hd : d ≤ levels p.D) : 0.03 ≤ p.credit d := by
  have hh : ((levels p.D:ℝ)+1)*p.charge = 1/1000 := by
    unfold charge
    field_simp
  have hw := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) p.charge_pos.le
  unfold credit
  linarith only [hw,hh,p.charge_pos]

lemma credit_step (d : ℕ) : p.credit (d+1) = p.credit d - p.charge - p.charge := by
  simp only [credit,Nat.cast_add,Nat.cast_one]
  ring

lemma T_ge : 1 ≤ p.T := by
  have hk := log_nonneg p.k1
  have hl : 1 ≤ 2*p.M/p.β := by
    rw [le_div_iff₀ p.β_pos,one_mul]
    have hβ := inv_le_one_of_one_le₀ (one_le_pow₀ p.cap_one (n := 100))
    exact (show p.β ≤ 1 from hβ).trans (by linarith only [p.M_two])
  have hsize : 0 ≤ prepSize p.K p.D p.M p.β := by
    unfold prepSize
    linarith only [log_nonneg hl,p.hd,
      log_nonneg (by linarith only [hk] : 1 ≤ 2+log p.K)]
  exact one_le_exp_iff.mpr (pow_nonneg hsize _)

def overhead (m A : ℝ) := loss p.penalty₀ p.R A p.top p.β p.b m p.G₀ p.β p.β

structure Costs (p : Plan t) : Prop where
  terminal : p.TerminalChecks
  scale : tiny p.K p.σ ≤ lowerScale p.K p.D p.δ ^ 2
  βle : p.β ≤ 1/100
  mismatch : p.G₀*p.mismatch + p.β ≤ 0.01
  raw : ∀ m : ℝ, 1 ≤ m → m ≤ p.cap →
    p.top*(TangentQuantum.raw p.b m*tiny p.K p.σ^18) ≤ p.charge
  transport : ∀ m A : ℝ, (p.m₀:ℝ) ≤ m → m ≤ p.cap → 0 ≤ A →
    A ≤ (p.J:ℝ)*m^(0.005:ℝ) → p.overhead m A ≤ p.charge

end Plan
end LogRank.TangentCoarse

