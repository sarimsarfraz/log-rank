module
public import LogRank.PPTVerifier.Rounding

/-! Exact register sizes and a polynomial bound on slots when the gap is inverse polynomial. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

def overhead (n L p : ℕ) := 1 + 2048 * n * (n + L) * p^2

variable [Fintype X]

lemma coin_count (X : Type) [Fintype X] [DecidableEq X] (t : ℕ) :
    Fintype.card (Coins X t) = 2^(t * Fintype.card X) := by
  simp only [Coins,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_mul]

variable [∀ j, Fintype (B j)] {q : X → ℕ}

lemma weight_bound (hq : ∀ j, Fintype.card (B j) = 2 ^ q j) :
    weight B ≤ (Fintype.card X:ℝ) + ∑ j, (q j:ℝ) := by
  have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← show (∑ _ : X, (1:ℝ)) = Fintype.card X by simp,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [hq,Nat.cast_pow,Nat.cast_ofNat,← pow_succ',log_pow]
  simpa [add_comm] using mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (q j+1))

lemma depth_cost (hq : ∀ j, Fintype.card (B j) = 2 ^ q j)
    {Δ : ℝ} (hΔ : 0 < Δ) (p : ℕ) (hp : 1 ≤ p * Δ) :
    2 ^ depth B Δ ≤ overhead (Fintype.card X) (∑ j, q j) p := by
  have hb : required B Δ ≤
      1024 * (Fintype.card X:ℝ) * (Fintype.card X + ∑ j, (q j:ℝ)) * p^2 := by
    rw [required,div_le_iff₀ (by positivity),mul_assoc _ ((p:ℝ)^2),← mul_pow]
    refine (mul_le_mul_of_nonneg_left (weight_bound hq) (by positivity :
      0 ≤ 1024 * (Fintype.card X:ℝ))).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
  have he := (depth_bounds B Δ).2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb
    (show (0:ℝ) ≤ 2 by norm_num)) _)
  rw [overhead]
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [he]

variable [DecidableEq X]

lemma proof_count (hq : ∀ j, Fintype.card (B j) = 2 ^ q j) :
    Fintype.card (Proofs B) = 2^(∑ j, q j) := by
  simp only [Proofs,System,Single,Coords,Fintype.card_prod,Fintype.card_pi,
    Fintype.card_unit,one_mul,Fintype.sum_unique,hq,prod_pow_eq_pow_sum]

lemma slot_count (hq : ∀ j, Fintype.card (B j) = 2 ^ q j) (t : ℕ) :
    Fintype.card (Slots B t) = 2^(2^t * ∑ j, q j) := by
  simp only [Slots,System,Many,Coords,Fintype.card_prod,Fintype.card_pi,
    Fintype.card_unit,one_mul,prod_const,card_univ,Fintype.card_fin,hq,← pow_mul,
    prod_pow_eq_pow_sum,← Finset.sum_mul,mul_comm (2^t)]

end LogRank.PPT.Verifier
