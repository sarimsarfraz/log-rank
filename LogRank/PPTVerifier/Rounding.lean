module
public import LogRank.PPTVerifier.Basic

/-! Choose the least power of two meeting the approximation target. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

def roundBits (r : ℝ) := Nat.clog 2 ⌈r⌉₊

lemma round_iff (r : ℝ) : roundBits r ≤ t ↔ r ≤ (2:ℝ)^t := by
  rw [roundBits,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

lemma round_lower (r : ℝ) : r ≤ (2:ℝ)^roundBits r := (round_iff _).mp le_rfl

lemma round_upper {r : ℝ} (hr : 0 ≤ r) : (2:ℝ)^roundBits r ≤ 1 + 2*r := by
  cases he : roundBits r with
  | zero => simpa only [pow_zero] using le_add_of_nonneg_right (b := 2*r) (by positivity)
  | succ n =>
    have hl : ¬ roundBits r ≤ n := by rw [he]; omega
    have hh := lt_of_not_ge (mt (round_iff r).mpr hl)
    rw [pow_succ]
    linarith

variable [Fintype X] [∀ j, Fintype (B j)]

def weight (B : X → Type) [∀ j, Fintype (B j)] :=
  ∑ j, log (2 * (Fintype.card (B j):ℝ))

def required (B : X → Type) [∀ j, Fintype (B j)] (Δ : ℝ) :=
  1024 * Fintype.card X * weight B / Δ^2

def depth (B : X → Type) [∀ j, Fintype (B j)] (Δ : ℝ) := roundBits (required B Δ)

lemma weight_nonneg (B : X → Type) [∀ j, Fintype (B j)] : 0 ≤ weight B := by
  refine sum_nonneg fun j _ => ?_
  by_cases he : Fintype.card (B j) = 0
  · simp [he]
  · have hh : 1 ≤ (Fintype.card (B j):ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    exact log_nonneg (by linarith)

lemma depth_bounds (B : X → Type) [∀ j, Fintype (B j)] (Δ : ℝ) :
    required B Δ ≤ (2:ℝ) ^ depth B Δ ∧ (2:ℝ)^depth B Δ ≤ 1 + 2 * required B Δ :=
  ⟨round_lower _,round_upper (div_nonneg (mul_nonneg (by positivity) (weight_nonneg B))
    (sq_nonneg _))⟩

lemma budget_eq (B : X → Type) [∀ j, Fintype (B j)] :
    Multi.budget Unit B (Single X) = weight B := by simp [Multi.budget,Single,weight]

lemma fraction_eq (X : Type) [Fintype X] (t : ℕ) :
    Multi.fraction (Single X) (Many X t) = (Fintype.card X:ℝ) / 2^t := by
  simp [Multi.fraction,Single,Many,div_eq_mul_inv]

lemma error (B : X → Type) [∀ j, Fintype (B j)] {Δ : ℝ} (hΔ : 0 < Δ)
    (ht : required B Δ ≤ (2:ℝ)^t) :
    32 * √(Multi.budget Unit B (Single X) * Multi.fraction (Single X) (Many X t)) ≤ Δ := by
  rw [budget_eq,fraction_eq,← le_div_iff₀' (by norm_num : (0:ℝ) < 32),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [required,div_le_iff₀ (by positivity)] at ht
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [ht]

end LogRank.PPT.Verifier
