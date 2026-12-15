module
public import LogRank.ShortMoves.Spec
public import LogRank.PowersEntropy.Tensor.Products
public import LogRank.Heat.Basic

/-! Positive product factors with controlled mixed second moments. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Matrix Entropy Real
namespace Factors
variable {ι : Type} [Fintype ι] {x y : ι → ℝ} {G t : ℝ} {n : ℕ}

lemma coord (hx : x ⬝ᵥ x ≤ G) (i : ι) : x i ^ 2 ≤ G := by
  rw [sq]
  exact (single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg _) (mem_univ i)).trans hx

lemma dot_bound (hg : 0 ≤ G) (hx : x ⬝ᵥ x ≤ G) (hy : y ⬝ᵥ y ≤ G) :
    |x ⬝ᵥ y| ≤ G := by
  have he : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ x y
  have hv : 0 ≤ y ⬝ᵥ y := sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hh := he.trans (mul_le_mul hx hy hv hg)
  rw [← sq] at hh
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hh) hg

def draw (c : ℝ) (x : ι → ℝ) (p : ι × Bool) := 1 + (if p.2 then c else -c) * x p.1

lemma draw_nn {c : ℝ} (hx : x ⬝ᵥ x ≤ G) (h : c^2*G ≤ 1) (p : ι × Bool) :
    0 ≤ draw c x p := by
  have he : (c * x p.1)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (coord hx p.1) (sq_nonneg _)).trans h
  unfold draw
  split <;> nlinarith

variable [Nonempty ι]

def dice (ι : Type) [Fintype ι] [Nonempty ι] := Law.uniform (ι × Bool)

lemma pair (c : ℝ) (x y : ι → ℝ) :
    (dice ι).E (fun w => draw c x w * draw c y w) =
      1 + (c^2/Fintype.card ι) * (x ⬝ᵥ y) := by
  have he (i : ι) :
      (∑ b, draw c x (i,b)*draw c y (i,b)) = 2 + 2*c^2*(x i*y i) := by
    rw [Fintype.sum_bool]
    simp [draw]
    ring
  rw [dice,Law.uniform_E,Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Fintype.card_prod,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,dotProduct]
  have hp : 0 < (Fintype.card ι:ℝ) := by positivity
  field_simp

lemma triple (c : ℝ) (x y : ι → ℝ) :
    (dice ι).E (fun w => draw c x w ^ 2 * draw c y w) =
      1 + (c^2/Fintype.card ι) * (x ⬝ᵥ x + 2*(x ⬝ᵥ y)) := by
  have he (i : ι) :
      (∑ b, (draw c x (i,b))^2 * draw c y (i,b)) =
        2 + 2*c^2*(x i*x i + 2*(x i*y i)) := by
    rw [Fintype.sum_bool]
    simp [draw]
    ring
  rw [dice,Law.uniform_E,Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Fintype.card_prod,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,dotProduct]
  have hp : 0 < (Fintype.card ι:ℝ) := by positivity
  field_simp

def weight (n : ℕ) (c : ℝ) (x : ι → ℝ) (ω : Fin n → ι × Bool) :=
  ∏ i, draw c x (ω i)

lemma weight_pair (n : ℕ) (c : ℝ) (x y : ι → ℝ) :
    ((dice ι).samples (Fin n)).E (fun w => weight n c x w * weight n c y w) =
      (1 + (c^2/Fintype.card ι) * (x ⬝ᵥ y))^n := by
  have h := PowersEntropy.samples_E_prod (dice ι)
    (fun _ : Fin n => fun w => draw c x w * draw c y w)
  simpa only [weight,prod_mul_distrib,pair,prod_const,card_univ,Fintype.card_fin] using h

lemma weight_triple (n : ℕ) (c : ℝ) (x y : ι → ℝ) :
    ((dice ι).samples (Fin n)).E (fun w => weight n c x w ^ 2 * weight n c y w) =
      (1 + (c^2/Fintype.card ι) * (x ⬝ᵥ x + 2*(x ⬝ᵥ y)))^n := by
  have h := PowersEntropy.samples_E_prod (dice ι)
    (fun _ : Fin n => fun w => draw c x w ^ 2 * draw c y w)
  simpa only [weight,prod_mul_distrib,← prod_pow,triple,prod_const,card_univ,Fintype.card_fin] using h

end Factors
end LogRank.ShortMoves
