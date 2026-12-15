module
public import LogRank.TangentOptimize.Jacobian

/-! The regularized pointwise objective and the two norm bounds at positive value. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def radial (ρ : ℝ) (v : Z → ℝ) := ρ^2 + v ⬝ᵥ v

def charge (H ρ : ℝ) (v : Z → ℝ) := (log (radial ρ v) - log (ρ^2))/(2*H^2)

def baseline (u t : Y → ℝ) (x : V → ℝ) (H : ℝ) := score u t - (x ⬝ᵥ x)/(2*H^2)

def objective (u : Y → ℝ) (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (P : Matrix Z V ℝ) (c : Z → ℝ) (H ρ : ℝ) (x : V → ℝ) :=
  baseline u (polynomial Q F x) x H - charge H ρ (P *ᵥ x - c)

variable {H ρ : ℝ} {u t : Y → ℝ} {x : V → ℝ} {v : Z → ℝ}
    {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {P : Matrix Z V ℝ} {c : Z → ℝ}

lemma score_eq (u t : Y → ℝ) :
    score u t = (vnorm u^2 - vnorm (u-t)^2)/2 := by
  rw [score,vnorm_sq,vnorm_sq,dot_sub_sq]
  ring

lemma radial_pos (hρ : 0 < ρ) (v : Z → ℝ) : 0 < radial ρ v :=
  add_pos_of_pos_of_nonneg (by positivity) (dot_nn _)

lemma charge_nn (hρ : 0 < ρ) (v : Z → ℝ) : 0 ≤ charge H ρ v :=
  div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (le_add_of_nonneg_right (dot_nn _)))) (by positivity)

lemma baseline_le : baseline u t x H ≤ score u t :=
  sub_le_self _ (div_nonneg (dot_nn _) (by positivity))

lemma score_max (hu : vnorm u ≤ 1) (t : Y → ℝ) : score u t ≤ 1/2 := by
  rw [score_eq]
  nlinarith only [sq_nonneg (vnorm (u-t)),pow_le_pow_left₀ (vnorm_nn _) hu 2]

lemma objective_le (hρ : 0 < ρ) :
    objective u Q F P c H ρ x ≤ baseline u (polynomial Q F x) x H :=
  sub_le_self _ (charge_nn hρ _)

lemma baseline_bounds (hH : 0 < H) (hu : vnorm u ≤ 1)
    (hx : 0 ≤ baseline u t x H) : vnorm x ≤ H ∧ vnorm (u-t) ≤ 1 := by
  have h : x ⬝ᵥ x / (2*H^2) ≤ 1/2 := le_trans (sub_nonneg.mp hx) (score_max hu t)
  rw [div_le_iff₀ (by positivity), ← vnorm_sq] at h
  have hh := hx.trans baseline_le
  rw [score_eq] at hh
  constructor
  · exact le_of_sq_le_sq (by linarith) hH.le
  · exact le_of_sq_le_sq (by linarith only [hh,pow_le_pow_left₀ (vnorm_nn _) hu 2]) zero_le_one

lemma objective_bounds (hH : 0 < H) (hρ : 0 < ρ) (hu : vnorm u ≤ 1)
    (hx : 0 ≤ objective u Q F P c H ρ x) :
    vnorm x ≤ H ∧ vnorm (u-polynomial Q F x) ≤ 1 :=
  baseline_bounds hH hu (hx.trans (objective_le hρ))

end LogRank.TangentOptimize
