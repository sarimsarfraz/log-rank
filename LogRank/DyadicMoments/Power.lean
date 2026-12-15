module
public import LogRank.ParkMany.Bound

/-! Convolution powers as sums over ordered decompositions, retaining the zero letter. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Moments
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park.Many

variable {G : Type} [AddCommGroup G] [Fintype G]

def power (v : G → ℝ) (n : ℕ) (h : G) :=
  ∑ x ∈ fiber (Fin n) h, ∏ i, v (x i)

def cut (v : G → ℝ) (a : G) := if a = 0 then 0 else v a

variable (v : G → ℝ)

lemma power_zero (h : G) : power v 0 h = if h = 0 then 1 else 0 := by
  by_cases hz : h = 0
  · simp [power,fiber,hz]
  · simp [power,fiber,hz,Ne.symm hz]

lemma power_succ (n : ℕ) (h : G) :
    power v (n+1) h = ∑ a, v a * power v n (h-a) := by
  rw [power,fiber,sum_filter,← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => G)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [power,fiber,sum_filter,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,mul_ite,mul_zero,
    eq_sub_iff_add_eq,add_comm a]

lemma power_nn (hv : ∀ a, 0 ≤ v a) (n : ℕ) (h : G) : 0 ≤ power v n h :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hv _

omit [Fintype G] in
lemma cut_nn (hv : ∀ a, 0 ≤ v a) (h : G) : 0 ≤ cut v h := by
  simp only [cut]
  split
  · exact le_rfl
  exact hv _

lemma cut_split (g : G → ℝ) :
    (∑ a, cut v a * g a) = ∑ a, v a * g a - v 0 * g 0 := by
  rw [← sum_erase_eq_sub (mem_univ (0:G)) (f := fun a => v a * g a)]
  rw [← sum_erase_add _ _ (mem_univ (0:G))]
  simp only [cut,↓reduceIte,zero_mul,add_zero]
  refine sum_congr rfl fun a ha => ?_
  rw [ite_eq_right (mem_erase.mp ha).1]

lemma weight_split (h₀ : v 0 = 1) (n : ℕ) (h : G) :
    power v (n+1) h = power v n h + ∑ a, cut v a * power v n (h-a) := by
  rw [cut_split v (fun a => power v n (h-a)),power_succ,h₀,sub_zero,one_mul,add_sub_cancel]

end LogRank.Dyadic.Moments
