module
public import LogRank.TangentArity.Words

/-! Averaging tensor entries over all permutations. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω A I : Type} [Fintype Ω] [Fintype A] [Fintype I]
  [DecidableEq A]

lemma norm_meanC_le (p : Law Ω) (f : Ω → ℂ) :
    ‖meanC p f‖ ≤ p.E (fun x => ‖f x‖) := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun x _ => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (p.nn x)]

lemma norm_meanC_sq (p : Law Ω) (f : Ω → ℂ) :
    ‖meanC p f‖^2 ≤ p.E (fun x => ‖f x‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_meanC_le p f) _).trans (p.sq_E_le _)

def sym (f : (A → I) → ℂ) (a : A → I) :=
  meanC (uniform (Equiv.Perm A)) (fun σ => f (a ∘ σ))

omit [Fintype I] in
lemma sym_symmetric (f : (A → I) → ℂ) : Symmetric (sym f) := by
  intro a τ
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp only [uniform_apply]
  rfl

lemma poly_perm (f : (A → I) → ℂ) (x : I → ℂ) (σ : Equiv.Perm A) :
    (∑ a, f (a ∘ σ) * word x a) = poly f x := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl I)) _ _ fun a => ?_
  change f (a ∘ σ) * word x a = f (a ∘ σ) * word x (a ∘ σ)
  rw [word_perm]

lemma poly_sym (f : (A → I) → ℂ) (x : I → ℂ) :
    poly (sym f) x = poly f x := by
  unfold poly sym
  simp_rw [← meanC_mul_right]
  rw [← meanC_sum]
  simp_rw [poly_perm,meanC_const]
  rfl

lemma cnorm_sym (f : (A → I) → ℂ) : cnorm (sym f)^2 ≤ cnorm f^2 := by
  rw [cnorm_sq]
  unfold sym
  refine (sum_le_sum (s := univ) fun a _ => norm_meanC_sq (uniform (Equiv.Perm A)) (fun σ => f (a ∘ σ))).trans ?_
  rw [← E_sum]
  refine E_le_of_forall_le _ fun σ _ => ?_
  rw [cnorm_sq]
  exact le_of_eq (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl I)) _ _ fun _ => rfl)

end LogRank.TangentArity.Transport

