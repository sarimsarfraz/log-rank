module
public import LogRank.TangentArity.Concentration
public import LogRank.Heat.Asymmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Small increments from the unit circle

An additional independent quarter turn gives the sharp subgaussian
constant. A sufficiently long cyclic orbit gives exact orthogonality of
the finitely many monomials needed at any chosen degree.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

lemma meanC_pair (p : Law Ω) (q : Law Γ) (f : Ω × Γ → ℂ) :
    meanC (p.pair q) f = meanC p (fun x => meanC q (fun y => f (x,y))) := by
  simp only [meanC,Fintype.sum_prod_type,pair_apply,mul_sum,Complex.ofReal_mul,mul_assoc]

lemma meanC_mul_left (p : Law Ω) (a : ℂ) (f : Ω → ℂ) :
    meanC p (fun x => a*f x) = a * meanC p f := by
  simp only [meanC,mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma meanC_mul_right (p : Law Ω) (f : Ω → ℂ) (a : ℂ) :
    meanC p (fun x => f x*a) = meanC p f * a := by
  simp only [meanC,sum_mul,mul_assoc]

def turns : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

lemma turns_unit (i : Fin 4) : ‖turns i‖ = 1 := by
  fin_cases i <;> simp [turns]

lemma turns_center : meanC (uniform (Fin 4)) turns = 0 := by
  norm_num [meanC,uniform_apply,Fin.sum_univ_succ,turns]

lemma turns_mgf (z : ℂ) :
    (uniform (Fin 4)).E (fun x => exp (2*(z * turns x).re)) ≤ exp (‖z‖^2) := by
  refine le_trans (b := cosh (z.re + z.im) * cosh (z.re - z.im)) ?_ ?_
  · apply le_of_eq
    have hh (a b : ℝ) : cosh (a+b) * cosh (a-b) =
        (exp (2*a) + exp (-2*a) + exp (2*b) + exp (-2*b))/4 := by
      rw [cosh_eq,cosh_eq,div_mul_div_comm,add_mul,mul_add,mul_add]
      simp only [← exp_add]
      ring_nf
    rw [hh]
    norm_num [E,uniform_apply,Fin.sum_univ_succ,turns]
    ring_nf
  · refine (mul_le_mul (cosh_le_exp_half_sq _) (cosh_le_exp_half_sq _)
      (cosh_pos _).le (exp_pos _).le).trans ?_
    rw [← exp_add,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    exact le_of_eq (congrArg exp (by ring))

def root (N : ℕ) := Complex.exp (2 * (π:ℂ) * Complex.I / ↑(N+1 : ℕ))

lemma root_primitive (N : ℕ) : IsPrimitiveRoot (root N) (N+1) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

lemma root_unit (N : ℕ) : ‖root N‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (root_primitive N).pow_eq_one (by omega)

abbrev Alphabet (N : ℕ) := Fin (N+1) × Fin 4

def circle (N : ℕ) : Site (Alphabet N) where
  u := (uniform (Fin (N+1))).pair (uniform (Fin 4))
  v x := root N ^ x.1.val * turns x.2
  full := by
    intro x
    rw [pair_apply,uniform_apply,uniform_apply,Fintype.card_fin,Fintype.card_fin]
    positivity
  unit := by intro x; rw [norm_mul,norm_pow,root_unit,turns_unit,one_pow,one_mul]
  center := by
    rw [meanC_pair]
    simp_rw [meanC_mul_left,turns_center,mul_zero,meanC_const]
  mgf := by
    intro z
    rw [E_pair]
    refine E_le_of_forall_le _ fun i _ => ?_
    simp_rw [← mul_assoc z]
    simpa only [norm_mul,norm_pow,root_unit,one_pow,mul_one] using turns_mgf (z*root N^i.val)

def Circular (s : Site Ω) (N : ℕ) : Prop :=
  ∀ k l : ℕ, k ≤ N → l ≤ N →
    meanC s.u (fun x => s.v x ^ k * star (s.v x ^ l)) = if k = l then 1 else 0

lemma circle_orthogonal (N : ℕ) : Circular (circle N) N := by
  intro k l hk hl
  split
  · next h =>
    subst l
    have he (x : Alphabet N) : (circle N).v x ^ k * star ((circle N).v x ^ k) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,
        (circle N).unit,one_pow,one_pow,Complex.ofReal_one]
    simp_rw [he,meanC_const]
  · next h =>
    let r := root N ^ k * star (root N ^ l)
    have hr : r ≠ 1 := by
      unfold r
      rw [Complex.star_def,← Complex.inv_eq_conj (by rw [norm_pow,root_unit,one_pow])]
      intro he
      exact h ((root_primitive N).pow_inj (by omega) (by omega)
        ((mul_inv_eq_one₀ (pow_ne_zero _ (norm_pos_iff.mp (by rw [root_unit]; norm_num)))).mp he))
    have hs : r^(N+1) = 1 := by
      unfold r
      rw [mul_pow,← star_pow,← pow_mul,← pow_mul,mul_comm k,mul_comm l,
        pow_mul,pow_mul,(root_primitive N).pow_eq_one,one_pow,one_pow,star_one,mul_one]
    have hm : meanC (uniform (Fin (N+1))) (fun i => r^i.val) = 0 := by
      simp only [meanC,uniform_apply,← mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun i => r^i),geom_sum_eq hr,hs,sub_self,zero_div,mul_zero]
    have he (i : Fin (N+1)) (j : Fin 4) :
        (circle N).v (i,j) ^ k * star ((circle N).v (i,j) ^ l) =
          r ^ i.val * (turns j ^ k * star (turns j ^ l)) := by
      simp only [circle,r,mul_pow,star_mul',← star_pow,← pow_mul]
      rw [mul_comm i.val k,mul_comm i.val l]
      ring
    change meanC ((uniform _).pair (uniform _)) _ = _
    rw [meanC_pair]
    simp_rw [he,meanC_mul_left,meanC_mul_right,hm,zero_mul]

end LogRank.TangentArity.Transport

