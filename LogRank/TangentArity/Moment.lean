module
public import LogRank.TangentArity.Mesh
public import LogRank.TangentArity.Distinct

/-! Factorial moments of homogeneous polynomials on the finite mesh. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω]
  [DecidableEq A] [DecidableEq I] {L N : ℕ} {s : Site Ω}

def spread (L : ℕ) (f : (A → I) → ℂ) (a : A → Grid I L) := f (Prod.fst ∘ a)

omit [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I] in
lemma Symmetric.spread {f : (A → I) → ℂ} (h : Symmetric f) (L : ℕ) :
    Symmetric (spread L f) := fun a σ => h (Prod.fst ∘ a) σ

def decomp (A I : Type) (L : ℕ) : (A → Grid I L) ≃ (A → I) × (A → Fin L) :=
  Equiv.arrowProdEquivProdArrow A (fun _ => I) (fun _ => Fin L)

omit [DecidableEq I] in
lemma poly_aggregate (f : (A → I) → ℂ) (z : Grid I L → ℂ) :
    poly f (aggregate z) = (step L)^(Fintype.card A) * poly (spread L f) z := by
  rw [poly,poly,← Equiv.sum_comp (decomp A I L).symm,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [word]
  simp only [aggregate,prod_mul_distrib,prod_const,card_univ,
    Fintype.prod_sum (fun i j => z (a i,j))]
  rw [mul_left_comm, mul_sum]
  rfl

theorem gaussian_identity (f : (A → I) → ℂ)
    (hc : Circular s N) (hN : Fintype.card A ≤ N) (hL : 0 < L) :
    (L:ℝ) ^ (Fintype.card A) *
      (draws s I L).E (fun x => ‖poly f (gaussian s x)‖^2) =
      ∑ a, (∑ b : A → Fin L, weight (fun i => (a i,b i))) * ‖sym f a‖^2 := by
  simp_rw [← poly_sym f,gaussian,poly_aggregate,norm_mul,mul_pow,norm_pow]
  rw [E_mul_left,← mul_assoc,← pow_mul,mul_comm _ 2,pow_mul,step_sq,← mul_pow,
    mul_one_div_cancel (by positivity : (L:ℝ) ≠ 0),one_pow,one_mul]
  rw [draws,exact_moment hc hN ((sym_symmetric f).spread L),
    ← Equiv.sum_comp (decomp A I L).symm,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => by rw [sum_mul]; rfl

theorem gaussian_upper (f : (A → I) → ℂ)
    (hc : Circular s N) (hN : Fintype.card A ≤ N) (hL : 0 < L) :
    (draws s I L).E (fun x => ‖poly f (gaussian s x)‖^2) ≤
      (Fintype.card A).factorial * cnorm f^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cnorm_sym f)
    (Nat.cast_nonneg (Fintype.card A).factorial))
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < (L:ℝ)) (Fintype.card A))
  rw [gaussian_identity f hc hN hL,cnorm_sq,← mul_assoc,mul_sum]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (weight_total a L) (sq_nonneg _)

theorem gaussian_lower (f : (A → I) → ℂ)
    (hc : Circular s N) (hN : Fintype.card A ≤ N) (hL : 0 < L)
    (hd : 2*(Fintype.card A)^2 ≤ L) :
    ((Fintype.card A).factorial:ℝ)/2 * cnorm (sym f)^2 ≤
      (draws s I L).E (fun x => ‖poly f (gaussian s x)‖^2) := by
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < (L:ℝ)) (Fintype.card A))
  rw [gaussian_identity f hc hN hL,cnorm_sq,← mul_assoc,
    ← mul_div_assoc,← div_mul_eq_mul_div,mul_sum]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (weight_total_lower a hL hd) (sq_nonneg _)

end LogRank.TangentArity.Transport

