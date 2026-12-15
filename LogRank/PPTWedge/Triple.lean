module
public import LogRank.PPTWedge.Cyclic

/-! A one-register contraction of an antisymmetric triple has squared norm at most one third. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type}

structure Alt (T : Matrix (H × H) H ℂ) : Prop where
  left : ∀ i j k, T (i,j) k = -T (j,i) k
  right : ∀ i j k, T (i,j) k = -T (i,k) j

def cycle (H : Type) : Perm ((H × H) × H) where
  toFun x := ((x.1.2,x.2),x.1.1)
  invFun x := ((x.2,x.1.1),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def probe (x : H × H → ℂ) (v : H → ℂ) (p : (H × H) × H) : ℂ := x p.1 * conj (v p.2)

variable {T : Matrix (H × H) H ℂ}

lemma Alt.invariant (h : Alt T) :
    Function.uncurry T ∘ cycle H = Function.uncurry T := by
  funext ⟨⟨i,j⟩,k⟩
  change T (j,k) i = T (i,j) k
  rw [h.left i j k, h.right j i k, neg_neg]

variable [Fintype H]

lemma Alt.annihilate (h : Alt T) (v : H → ℂ) (j : H) :
    ∑ k, v k * (T *ᵥ v) (j,k) = 0 := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  let a := ∑ k, ∑ l, v k * (T (j,k) l * v l)
  have ha : a = -a := by
    unfold a
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    rw [h.right j k l]
    ring
  have he : (2 : ℂ) * a = 0 := by rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact ha
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

lemma Alt.orthogonal (h : Alt T) (v : H → ℂ) :
    bracket (probe (T *ᵥ v) v) (probe (T *ᵥ v) v ∘ cycle H) = 0 := by
  rw [bracket, Fintype.sum_prod_type]
  refine sum_eq_zero fun ⟨i,j⟩ _ => ?_
  let w := T *ᵥ v
  calc
    _ = conj (w (i,j)) * conj (v i) * ∑ k, v k * w (j,k) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      change conj (w (i,j) * conj (v k)) * (w (j,k) * conj (v i)) = _
      rw [map_mul, starRingEnd_self_apply]
      ring
    _ = 0 := by rw [show (∑ k, v k * w (j,k)) = 0 from h.annihilate v j, mul_zero]

lemma probe_eval (T : Matrix (H × H) H ℂ) (x : H × H → ℂ) (v : H → ℂ) :
    bracket (probe x v) (Function.uncurry T) = bracket x (T *ᵥ v) := by
  rw [bracket, bracket, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  simp only [probe, map_mul, starRingEnd_self_apply, Function.uncurry,
    mulVec, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma probe_mass (x : H × H → ℂ) (v : H → ℂ) :
    sqSum (probe x v) = sqSum x * sqSum v := by
  rw [sqSum, Fintype.sum_prod_type]
  simp only [sqSum, probe, norm_mul, Complex.norm_conj, mul_pow, Finset.sum_mul, Finset.mul_sum]
  exact sum_comm

lemma tensor_mass (T : Matrix (H × H) H ℂ) : sqSum (Function.uncurry T) = mass T := by
  rw [sqSum, Fintype.sum_prod_type, sum_comm, mass_eq]
  rfl

lemma Alt.bound (h : Alt T) (v : H → ℂ) :
    3 * sqSum (T *ᵥ v) ≤ sqSum v * mass T := by
  by_cases hz : sqSum (T *ᵥ v) = 0
  · rw [hz, mul_zero]
    exact mul_nonneg (sqSum_nn _) (mass_nonneg _)
  have hcs := cyclic_cs _ _ _ (fun _ => rfl) (h.orthogonal v) h.invariant
  rw [probe_eval, bracket_norm, probe_mass, tensor_mass] at hcs
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (sqSum_nn _) (Ne.symm hz))
  nlinarith

end LogRank.PPT.Wedge
