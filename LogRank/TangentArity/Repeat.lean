module
public import LogRank.TangentArity.Moment

/-! High moments by applying the degree-two estimate to repeated tensors. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω]
  [DecidableEq A] [DecidableEq I] {L N n : ℕ} {s : Site Ω}

def repeated (f : (A → I) → ℂ) (n : ℕ) : (Fin n × A → I) → ℂ :=
  pw n f ∘ Equiv.curry (Fin n) A I

omit [DecidableEq I] in
lemma poly_repeated (f : (A → I) → ℂ) (x : I → ℂ) (n : ℕ) :
    poly (repeated f n) x = (poly f x)^n := by
  change _ = (f ⬝ᵥ word x)^n
  rw [← dot_pw]
  refine Fintype.sum_equiv (Equiv.curry (Fin n) A I) _ _ fun a => ?_
  simp only [repeated,Function.comp_apply,word,pw,Fintype.prod_prod_type]
  rfl

omit [DecidableEq I] in
lemma cnorm_repeated (f : (A → I) → ℂ) (n : ℕ) :
    cnorm (repeated f n) = cnorm f ^ n := by
  rw [← cnorm_pw,cnorm,cnorm]
  exact congrArg sqrt (Fintype.sum_equiv (Equiv.curry (Fin n) A I) _ _ fun a => rfl)

theorem upper (f : (A → I) → ℂ) (hf : cnorm f ≤ 1)
    (hc : Circular s N) (hN : n * Fintype.card A ≤ N) (hL : 0 < L) :
    (draws s I L).E (fun x => (‖poly f (gaussian s x)‖^2)^n) ≤
      (n * Fintype.card A).factorial := by
  have hw := gaussian_upper (repeated f n) hc (by rw [Fintype.card_prod,Fintype.card_fin]; exact hN) hL
  simp only [poly_repeated,norm_pow,Fintype.card_prod,Fintype.card_fin,cnorm_repeated] at hw
  simp_rw [pow_right_comm _ 2 n]
  refine hw.trans ?_
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (pow_nonneg (cnorm_nn f) n)
    (pow_le_one₀ (cnorm_nn f) hf))

theorem lower (f : (A → I) → ℂ) (hc : Circular s N)
    (hN : n * Fintype.card A ≤ N) (hL : 0 < L)
    (hd : 2*(n * Fintype.card A)^2 ≤ L) :
    ((n * Fintype.card A).factorial:ℝ)/2 * cnorm (sym (repeated f n))^2 ≤
      (draws s I L).E (fun x => (‖poly f (gaussian s x)‖^2)^n) := by
  have hw := gaussian_lower (repeated f n) hc (by rw [Fintype.card_prod,Fintype.card_fin]; exact hN)
    hL (by rw [Fintype.card_prod,Fintype.card_fin]; exact hd)
  simp only [poly_repeated,norm_pow,Fintype.card_prod,Fintype.card_fin] at hw
  simp_rw [pow_right_comm _ 2 n]
  exact hw

end LogRank.TangentArity.Transport

