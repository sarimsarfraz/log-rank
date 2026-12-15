module
public import LogRank.PPTPacking.Geometry

/-!
# Fourth-order witnesses for interpolation on the span of tensor squares
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X : Type} [Fintype I] {γ : ℝ} {u : X → I → ℝ}

def square (a : I → ℝ) : I × I → ℂ :=
  fun p => (a p.1 : ℂ) * (a p.2 : ℂ)

/-- Exchange the middle pair of indices of a fourth-order tensor. -/
def Middle (T : Mat (I × I)) :=
  ∀ i j k l, T (i,j) (k,l) = T (i,k) (j,l)

lemma square_inner (a b : I → ℝ) :
    square a ⬝ᵥ square b = ↑((∑ i, a i * b i)^2) := by
  simp only [dotProduct,square,Fintype.sum_prod_type,
    Complex.ofReal_sum,Complex.ofReal_mul,sq,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma form_ray {T : Mat (I × I)} (ht : Middle T) (a b : I → ℝ) :
    form T (ray a) (ray b) = (square a ⬝ᵥ T *ᵥ square b).re := by
  unfold form
  congr 1
  simp only [trace,diag_apply,Fintype.sum_prod_type,Matrix.mul_apply,kroneckerMap_apply,
    ray_apply,Matrix.mulVec,dotProduct,square,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    rw [ht]
    ring

/-- Reproducing the inner products of the squares suffices, even when the
test matrix does not map their span to itself. -/
theorem of_compression {T : Mat (I × I)} (ht : Test T) (hm : Middle T)
    (hc : ∀ x y, square (u x) ⬝ᵥ T *ᵥ square (u y) =
      γ • (square (u x) ⬝ᵥ square (u y))) : Interpolates u γ := by
  refine ⟨T,ht,fun x y => ?_⟩
  rw [form_ray hm,hc,square_inner,Complex.real_smul,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem of_squares {T : Mat (I × I)} (ht : Test T) (hm : Middle T)
    (hc : ∀ x, T *ᵥ square (u x) = γ • square (u x)) : Interpolates u γ :=
  of_compression ht hm fun x y => by rw [hc,dotProduct_smul]

/-- The diagonal tensor corresponding to the identity matrix. -/
def omega (I : Type) : I × I → ℂ := fun p => if p.1 = p.2 then 1 else 0

def correction (K : Mat (I × I)) (γ : ℝ) : Mat (I × I) :=
  Matrix.of fun p q => ((γ:ℂ)/2) *
    ((if p = q then 1 else 0) + (if p.swap = q then 1 else 0) - K p q)

lemma correction_action (K : Mat (I × I)) (γ : ℝ) (v : I × I → ℂ) (p : I × I) :
    (correction K γ *ᵥ v) p = (γ:ℂ)/2 * (v p + v p.swap - (K *ᵥ v) p) := by
  simp only [Matrix.mulVec,dotProduct,correction,Matrix.of_apply,mul_assoc,
    ← Finset.mul_sum,sub_mul,add_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

lemma correction_fixes {K : Mat (I × I)} (γ : ℝ) {a : I → ℝ} (ha : K *ᵥ square a = 0) :
    correction K γ *ᵥ square a = γ • square a := by
  ext p
  rw [correction_action,ha,Pi.zero_apply,Pi.smul_apply,Complex.real_smul]
  dsimp [square]
  ring


def kr (i j : I) : ℂ := if i = j then 1 else 0

def centered (R : Mat (I × I)) : Mat (I × I) :=
  Matrix.of fun p q => R p q - kr p.1 p.2 * kr q.1 q.2

omit [Fintype I] in
lemma kr_comm (i j : I) : kr i j = kr j i := by simp [kr,eq_comm]

omit [Fintype I] in
lemma kr_star (i j : I) : star (kr i j) = kr i j := by unfold kr; split <;> simp

omit [Fintype I] in
lemma kr_pair (i j k l : I) :
    (if (i,j) = (k,l) then (1:ℂ) else 0) = kr i k * kr j l := by
  by_cases h : i = k <;> simp [kr,h]

omit [Fintype I] in
lemma correction_entry (R : Mat (I × I)) (γ : ℝ) (i j k l : I) :
    correction (centered R) γ (i,j) (k,l) =
    (γ:ℂ)/2 * (kr i k * kr j l + kr i l * kr j k + kr i j * kr k l - R (i,j) (k,l)) := by
  simp only [correction,Matrix.of_apply,centered,Prod.swap_prod_mk,kr_pair]
  ring

omit [Fintype I] in
lemma correction_middle {R : Mat (I × I)} (h : Middle R) (γ : ℝ) :
    Middle (correction (centered R) γ) := by
  intro i j k l
  rw [correction_entry,correction_entry,h,kr_comm k j]
  ring

omit [Fintype I] in
lemma correction_pt {R : Mat (I × I)} (h : pt R = R) (γ : ℝ) :
    pt (correction (centered R) γ) = correction (centered R) γ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change correction (centered R) γ (i,l) (k,j) = _
  have e : R (i,l) (k,j) = R (i,j) (k,l) := congrFun (congrFun h (i,j)) (k,l)
  rw [correction_entry,correction_entry,e,kr_comm l j,kr_comm l k,kr_comm k j]
  ring

omit [Fintype I] in
lemma correction_herm {R : Mat (I × I)} (h : R.IsHermitian) (γ : ℝ) :
    (correction (centered R) γ).IsHermitian := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have e : star (R (k,l) (i,j)) = R (i,j) (k,l) := congrFun (congrFun h.eq (i,j)) (k,l)
  rw [conjTranspose_apply,correction_entry,correction_entry]
  simp only [star_mul',star_div₀,star_add,star_sub,kr_star,e,star_ofNat,show star (γ:ℂ) = γ by simp]
  rw [kr_comm k i,kr_comm l j,kr_comm k j,kr_comm l i]
  ring

lemma centered_annihilates {R : Mat (I × I)} {a : I → ℝ}
    (ha : UnitVec a) (hr : R *ᵥ square a = omega I) : centered R *ᵥ square a = 0 := by
  ext p
  change (∑ q, (R p q - kr p.1 p.2 * kr q.1 q.2) * square a q) = 0
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← Finset.mul_sum (a:=kr p.1 p.2)]
  have h : ∑ q, R p q * square a q = kr p.1 p.2 := congrFun hr p
  rw [h,Fintype.sum_prod_type]
  simp only [kr,square,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,ha.inner,Complex.ofReal_one,mul_one,sub_self]

end LogRank.PPT.Packing
