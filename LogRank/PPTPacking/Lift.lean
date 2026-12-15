module
public import LogRank.PPTPacking.Polarization

/-!
# Signed lifts preserve both contraction conditions
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I J : Type} [Fintype I] [Fintype J]

def parity (a b : Bool) : ℂ := if a = b then 1 else -1

def lift (T : Mat (I × J)) : Mat ((Bool × I) × (Bool × J)) :=
  Matrix.of fun x y => if x.1.1 = y.1.1 then if x.2.1 = y.2.1 then
    parity x.1.1 x.2.1 * T (x.1.2,x.2.2) (y.1.2,y.2.2) else 0 else 0

omit [Fintype I] [Fintype J] in
lemma lift_herm {T : Mat (I × J)} (ht : T.IsHermitian) : (lift T).IsHermitian := by
  ext ⟨⟨a,i⟩,b,j⟩ ⟨⟨d,k⟩,e,l⟩
  by_cases ha : d = a
  · subst d
    by_cases hb : e = b
    · subst e
      have h := congrFun (congrFun ht.eq (i,j)) (k,l)
      rw [conjTranspose_apply] at h
      simp only [conjTranspose_apply,lift,Matrix.of_apply,ite_true,star_mul',h]
      by_cases h : a = b <;> simp [parity,h]
    simp [lift,hb,Ne.symm hb]
  simp [lift,ha,Ne.symm ha]

omit [Fintype I] [Fintype J] in
lemma pt_lift (T : Mat (I × J)) : pt (lift T) = lift (pt T) := by
  ext ⟨⟨a,i⟩,b,j⟩ ⟨⟨d,k⟩,e,l⟩
  by_cases hb : e = b
  · subst e
    rfl
  simp [pt,lift,hb,Ne.symm hb]

lemma split_sum {R : Type} [AddCommMonoid R]
    (g : (Bool × I) × (Bool × J) → R) :
    ∑ z, g z = ∑ a, ∑ b, ∑ z : I × J, g ((a,z.1),(b,z.2)) := by
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_comm

lemma lift_mass (T : Mat (I × J)) (v : (Bool × I) × (Bool × J) → ℂ)
    (a b : Bool) (z : I × J) :
    ‖(lift T *ᵥ v) ((a,z.1),(b,z.2))‖ =
      ‖(T *ᵥ (fun w => v ((a,w.1),(b,w.2)))) z‖ := by
  rw [Matrix.mulVec,dotProduct,split_sum]
  simp only [lift,Matrix.of_apply,ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq,
    mem_univ,ite_true,mul_assoc,← Finset.mul_sum,norm_mul]
  rw [show ‖parity a b‖ = 1 by unfold parity; split <;> simp,one_mul]
  rfl

lemma lift_contract {T : Mat (I × J)} (ht : Contraction T) : Contraction (lift T) := by
  intro v
  rw [split_sum,split_sum (fun z => ‖v z‖^2)]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  simp only [lift_mass]
  exact ht fun w => v ((a,w.1),(b,w.2))

lemma lift_test {T : Mat (I × J)} (ht : Test T) : Test (lift T) :=
  ⟨lift_herm ht.1,lift_contract ht.2.1,by rw [pt_lift]; exact lift_contract ht.2.2⟩

lemma lift_form (T : Mat (I × J)) (A : Mat (Bool × I)) (B : Mat (Bool × J)) :
    form (lift T) A B = form T (signed A) (signed B) := by
  unfold form
  congr 1
  rw [Matrix.trace,split_sum,Matrix.trace]
  simp only [diag_apply,Matrix.mul_apply,split_sum (I:=I) (J:=J),lift,Matrix.of_apply,
    ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq,mem_univ,ite_true,kroneckerMap_apply]
  rw [Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [parity,signed]
  ring

omit [Fintype I] in
lemma signed_sub (A B : Mat (Bool × I)) : signed (A - B) = signed A - signed B := by
  ext i j
  simp only [signed,Matrix.of_apply,Matrix.sub_apply]
  abel

lemma form_smul (T : Mat (I × J)) (A : Mat I) (B : Mat J) (r : ℝ) :
    form T (r • A) (r • B) = r^2 * form T A B := by
  have he : (r • A) ⊗ₖ (r • B) = r^2 • (A ⊗ₖ B) := by
    ext i j
    simp only [kroneckerMap_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_pow]
    ring
  rw [form,he,Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rfl

end LogRank.PPT.Packing
