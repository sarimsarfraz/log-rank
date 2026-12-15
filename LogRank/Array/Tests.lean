module
public import LogRank.BalanceBook.Payment
public import LogRank.Fourier
public import LogRank.GroupFusion.Phase
/-! Scalar arrays with complex phases, indexed by an arbitrary finite abelian group. -/
@[expose] public section
noncomputable section
namespace LogRank.Scalar
open Entropy Entropy.Law MonoidTest Finset Real
open scoped Classical ComplexConjugate

variable {A I : Type} [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
  {p μ : Law A} {σ : A → ℂ} {d D n : ℕ} {K L : ℝ}

open BalanceBook

/-- Characters separate every distinct pair of labels, with no assumption on the phases. -/
def tone (a : A) (z : ℂ) (χ : AddChar A ℂ) := z * χ a

lemma tone_unit (a : A) (z : ℂ) (hz : ‖z‖ = 1) : energy (tone a z) = 1 := by
  simp only [tone,energy,norm_mul,hz,AddChar.norm_apply,one_mul,one_pow,E_const]

lemma tone_size (a : A) (z : ℂ) : size (tone a z) = ‖z‖ := by
  simp only [size,energy,tone,norm_mul,AddChar.norm_apply,mul_one,E_const,
    sqrt_sq (norm_nonneg _)]

lemma tone_orth {a b : A} (h : a ≠ b) (z w : ℂ) : ip (tone a z) (tone b w) = 0 := by
  have he (χ : AddChar A ℂ) :
      conj (tone a z χ) * tone b w χ = (conj z*w) * χ (b-a) := by
    rw [tone,tone,map_mul, AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    ring
  simp_rw [ip,avg,he,← mul_sum,AddChar.sum_apply_eq_ite,ite_eq_right (sub_ne_zero.mpr h.symm),
    mul_zero]

omit [Fintype A] in
lemma tone_product (a b : A) (z w : ℂ) :
    tone a z * tone b w = tone (a+b) (z*w) := by
  funext χ
  simp only [Pi.mul_apply,tone,AddChar.map_add_eq_mul,mul_mul_mul_comm z]

def test (σ : A → ℂ) (i : A × A) := tone i.1 (σ i.1) * tone i.2 (σ i.2)

lemma test_unit (hu : ∀ a, ‖σ a‖ = 1) (i : A × A) : energy (test σ i) = 1 := by
  rw [test,tone_product]
  exact tone_unit _ _ (by rw [norm_mul,hu,hu,one_mul])

lemma test_size (hu : ∀ a, ‖σ a‖ = 1) (i : A × A) : size (test σ i) = 1 := by
  rw [size,test_unit hu,sqrt_one]

lemma mix_eq (p : Law A) (σ : A → ℂ) (a : A) :
    mix (test σ) (p.pair p) (univ.filter fun i => i.1+i.2 = a) =
      tone a (convSq (fun b => (p b:ℂ) * σ b) a) := by
  funext χ
  rw [mix, sum_filter, Fintype.sum_prod_type,convSq,Finset.sum_apply,tone,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (a-b)]
  · simp only [add_sub_cancel,ite_true,Pi.smul_apply,smul_eq_mul,pair_apply,Complex.ofReal_mul,
      test,tone_product,tone]
    ring
  · intro c _ hc
    have he : b+c ≠ a := fun e => hc (by rw [← e,add_sub_cancel_left])
    rw [ite_eq_right he]
  simp

end LogRank.Scalar
