module
public import LogRank.PPTPacking.Witness

/-!
# The norm of a collision matrix supported on nonzero fibers
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I A : Type} [Fintype I] [Zero A] {κ : ℝ}

/-- Ordered pairs with the same nonzero sum will be one application. -/
def fiber (g : I → A) (i : I) :=
  univ.filter (fun j => g i ≠ 0 ∧ g j = g i)

def collision (g : I → A) : Mat I :=
  Matrix.of fun i j => if j ∈ fiber g i then 1 else 0

lemma fiber_symm (g : I → A) (i j : I) : j ∈ fiber g i ↔ i ∈ fiber g j := by
  simp only [fiber,mem_filter,mem_univ,true_and]
  constructor <;> rintro ⟨h,e⟩ <;> exact ⟨e.symm ▸ h,e.symm⟩

lemma fiber_size {g : I → A} (hk : 0 ≤ κ)
    (h : ∀ a, a ≠ 0 → ((univ.filter fun i => g i = a).card:ℝ) ≤ κ)
    (i : I) : ((fiber g i).card:ℝ) ≤ κ := by
  by_cases he : g i = 0
  · simpa [fiber,he] using hk
  simpa [fiber,he] using h (g i) he

omit [Fintype I] in
lemma fiber_sum (s : Finset I) (v : I → ℂ) :
    ‖∑ i ∈ s, v i‖^2 ≤ s.card * ∑ i ∈ s, ‖v i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖v i‖)

lemma incidence (g : I → A) (q : I → ℝ) :
    ∑ i, ∑ j ∈ fiber g i, q j = ∑ j, (fiber g j).card * q j := by
  have he (i : I) : ∑ j ∈ fiber g i, q j = ∑ j, if i ∈ fiber g j then q j else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext j; simp [fiber_symm g i j]) fun _ _ => rfl
  simp only [he]
  rw [sum_comm]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

theorem collision_op {g : I → A} (hk : 0 ≤ κ)
    (h : ∀ a, a ≠ 0 → ((univ.filter fun i => g i = a).card:ℝ) ≤ κ) :
    Op (collision g) κ := by
  intro v
  have hb (i : I) : ‖(collision g *ᵥ v) i‖^2 ≤ κ * ∑ j ∈ fiber g i, ‖v j‖^2 := by
    simp only [Matrix.mulVec,dotProduct,collision,Matrix.of_apply,ite_mul,one_mul,zero_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter]
    exact (fiber_sum _ _).trans (mul_le_mul_of_nonneg_right (fiber_size hk h i) (by positivity))
  refine (sum_le_sum (s:=univ) fun i _ => hb i).trans ?_
  rw [← Finset.mul_sum,incidence,sq,mul_assoc,Finset.mul_sum (a:=κ) (f:=fun i => ‖v i‖^2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (fiber_size hk h i) (sq_nonneg _)) hk

end LogRank.PPT.Packing
