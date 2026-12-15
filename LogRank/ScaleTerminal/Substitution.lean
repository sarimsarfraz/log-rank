module
public import LogRank.ScaleTerminal.Expansion

/-! Summing the recursive approximation errors over all choices of terms. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {I J X W : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype W]
  [DecidableEq I] [DecidableEq J] {B C δ R : ℝ} {m : ℕ}
  {G : Collection X} {P : G.Form W} {μ : Law X}

lemma pi_card {U : I → Type} [∀ i, Fintype (U i)] (h : ∀ i, (Fintype.card (U i):ℝ) ≤ C) :
    (Fintype.card (∀ i, U i):ℝ) ≤ C ^ Fintype.card I := by
  rw [Fintype.card_pi, Nat.cast_prod, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun i _ => by positivity) (fun i _ => h i)

omit [DecidableEq I] [DecidableEq J] in
lemma abs_sum2 (f : I → J → ℝ) (h : ∀ i j, |f i j| ≤ R) :
    |∑ i, ∑ j, f i j| ≤ (Fintype.card I * Fintype.card J : ℝ) * R := by
  calc
    _ ≤ ∑ i, ∑ j, R := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j))
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

lemma Expansion.compare {U : I → Type} {V : J → Type} [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]
    (h : G.Compare μ P m δ) (hd : 0 ≤ δ) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hR : C * B ≤ R) (hI : Fintype.card I + Fintype.card J ≤ m)
    (a : ∀ i, Expansion G (U i)) (b : ∀ j, Expansion G (V j))
    {d : I → ℕ} {e : J → ℕ} (hde : (∑ i, d i)+(∑ j, e j) ≤ m)
    (ha : ∀ i, (a i).Valid (d i) C B) (hb : ∀ j, (b j).Valid (e j) C B)
    {A : Matrix (∀ j, V j) (∀ i, U i) ℝ} (hA : Small A) :
    |actualTest μ A (fun i => (a i).eval) (fun j => (b j).eval) -
        formalTest A (fun i => (a i).poly P) (fun j => (b j).poly P)| ≤ R^m*δ := by
  let k := Fintype.card I + Fintype.card J
  have hB0 := zero_le_one.trans hB
  have hC0 := zero_le_one.trans hC
  have hR1 := (one_le_mul_of_one_le_of_one_le hC hB).trans hR
  rw [actual_eq,formal_eq]
  simp only [← sum_sub_distrib]
  have hh (s : ∀ i, (a i).T) (t : ∀ j, (b j).T) :=
    compare_products h hB (fun i => (a i).term (s i)) (fun j => (b j).term (t j))
      ((add_le_add (sum_le_sum fun i _ => (ha i).size (s i))
        (sum_le_sum fun j _ => (hb j).size (t j))).trans hde)
      (fun i => (ha i).op (s i)) (fun j => (hb j).op (t j)) hA
  refine (abs_sum2 _ hh).trans ?_
  · calc
      _ ≤ C^k * (B^k * δ) := by
        rw [show C^k = C^Fintype.card I * C^Fintype.card J from pow_add _ _ _]
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (pi_card (U := fun i => (a i).T) fun i => (ha i).count) (pi_card (U := fun j => (b j).T) fun j => (hb j).count)
          (by positivity) (by positivity)) (by positivity)
      _ = (C*B)^k*δ := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (mul_nonneg hC0 hB0) hR _).trans (pow_le_pow_right₀ hR1 hI)) hd


end LogRank.ScaleTerminal
