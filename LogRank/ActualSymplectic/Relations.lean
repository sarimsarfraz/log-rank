module

public import LogRank.ActualSymplectic.Images

/-!
# Relations on orthogonal directions
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

/-- Three mutually orthogonal directions give an identity with four
factors on one side and three on the other. All coefficients are a, so
it also forces collapse over the field of order two. -/
lemma triple (u v w : Vec n F) (a : F)
    (huv : B u v = 0) (huw : B u w = 0) (hvw : B v w = 0) :
    T (u+v+w) a * T u a * T v a * T w a = T (u+v) a * T (u+w) a * T (v+w) a := by
  have hvu : B v u = 0 := by rw [B_swap,huv,neg_zero]
  have hwu : B w u = 0 := by rw [B_swap,huw,neg_zero]
  have hwv : B w v = 0 := by rw [B_swap,hvw,neg_zero]
  apply act_ext
  intro x
  simp only [act_mul,act_T,B_add,B_add',B_smul,B_self,huv,huw,hvw,hvu,hwu,hwv,
    mul_zero,add_zero]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma pair (u v : Vec n F) (a : F) (huv : B u v = 0) :
    T (u+v) a * T (u-v) a = T u (2*a) * T v (2*a) := by
  have hvu : B v u = 0 := by rw [B_swap,huv,neg_zero]
  apply act_ext
  intro x
  simp only [act_mul,act_T,B_add,B_add',B_sub,B_sub',B_smul,B_self,huv,hvu,
    mul_zero,sub_zero,add_zero]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def axis (F : Type) [Field F] (i : n) : Vec n F := Pi.single (.inl i) 1

omit [Fintype n] in
@[simp] lemma axis_here (i : n) : axis F i (.inl i) = 1 := by simp [axis]

omit [Fintype n] in
lemma axis_away {i j : n} (hij : i ≠ j) : axis F i (.inl j) = 0 := by simp [axis,hij.symm]

omit [Fintype n] in
lemma axis_nonzero (i : n) : axis F i ≠ 0 :=
  fun he => one_ne_zero ((axis_here i).symm.trans (congrFun he (.inl i)))

lemma axis_pair (i j : n) : B (axis F i) (axis F j) = 0 := by simp [B_formula,axis]

omit [Fintype n] in
lemma axis_add {i j : n} (hij : i ≠ j) : axis F i + axis F j ≠ 0 := by
  intro he
  have h := congrFun he (.inl i)
  simp only [Pi.add_apply,axis_here,axis_away hij.symm,Pi.zero_apply,add_zero] at h
  exact one_ne_zero h


variable [Finite F] {Q : Type} [Group Q] (p : symplecticGroup n F →* Q)
  (h : ¬ p.ker ≤ center (symplecticGroup n F))
include h

theorem collapse_three (hn : 3 ≤ Fintype.card n) (x : Vec n F) (a : F) :
    p (T x a) = 1 := by
  by_cases hx : x = 0
  · have he : T x a = 1 := act_ext fun _ => by simp [hx,act_T]
    rw [he,map_one]
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne n
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i,j}) (t := univ) (by simp [hij]; omega)
  have hki : k ≠ i ∧ k ≠ j := by simpa using hk
  have hn' : axis F i + axis F j + axis F k ≠ 0 := by
    intro he
    have hh := congrFun he (.inl i)
    simp only [Pi.add_apply,axis_here,axis_away hij.symm,axis_away hki.1,
      Pi.zero_apply,add_zero] at hh
    exact one_ne_zero hh
  have he := congrArg p (triple _ _ _ a (axis_pair i j) (axis_pair i k) (axis_pair j k))
  simp only [map_mul,
    equal_images p h hn' hx,
    equal_images p h (axis_nonzero i) hx,
    equal_images p h (axis_nonzero j) hx,
    equal_images p h (axis_nonzero k) hx,
    equal_images p h (axis_add hij) hx,
    equal_images p h (axis_add hki.1.symm) hx,
    equal_images p h (axis_add hki.2.symm) hx] at he
  exact mul_left_cancel (he.trans (mul_one _).symm)

theorem collapse_odd (hn : 2 ≤ Fintype.card n) (ho : (2:F) ≠ 0) (x : Vec n F) (a : F) :
    p (T x a) = 1 := by
  by_cases hx : x = 0
  · have he : T x a = 1 := act_ext fun _ => by simp [hx,act_T]
    rw [he,map_one]
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨i,j,hij⟩ := exists_pair_ne n
  have hn' : axis F i - axis F j ≠ 0 := by
    intro he
    have hh := congrFun he (.inl i)
    simp only [Pi.sub_apply,axis_here,axis_away hij.symm,Pi.zero_apply,sub_zero] at hh
    exact one_ne_zero hh
  have he := congrArg p (pair _ _ (a/2) (axis_pair i j))
  rw [mul_div_cancel₀ _ ho,map_mul,map_mul,equal_images p h (axis_add hij) hx,
    equal_images p h hn' hx,equal_images p h (axis_nonzero i) hx,
    equal_images p h (axis_nonzero j) hx,← map_mul,T_mul,← two_mul,mul_div_cancel₀ _ ho] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

#print axioms collapse_three
#print axioms collapse_odd

end LogRank.ActualSymplectic
