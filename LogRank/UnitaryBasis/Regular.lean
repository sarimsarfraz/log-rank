module

public import LogRank.UnitaryBasis.Split

/-! The left regular action and the degree count from character multiplicities. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Module Finset
namespace LogRank.GroupEntropy

variable (G : Type) [Group G] [Fintype G]

def regular : Action G (EuclideanSpace ℂ G) where
  ρ :=
    { toFun := fun g =>
       { toFun := fun x => WithLp.toLp 2 fun t => x (g⁻¹ * t)
         map_add' := by intro x y; rfl
         map_smul' := by intro z x; rfl }
      map_one' := by
        apply LinearMap.ext
        intro x
        ext t
        change x (1⁻¹ * t) = x t
        simp
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro x
        ext t
        change x ((a*b)⁻¹ * t) = x (b⁻¹ * (a⁻¹ * t))
        rw [mul_inv_rev, mul_assoc] }
  adj g x y := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun t => ?_
    change ⟪x (g⁻¹ * t), y t⟫_ℂ = ⟪x (g⁻¹ * t), y (g⁻¹⁻¹ * (g⁻¹ * t))⟫_ℂ
    rw [inv_mul_cancel_left]

variable {G}

lemma regular_char (g : G) :
    (regular G).char g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  rw [Action.char, LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun G ℂ).toBasis,
    Matrix.trace]
  have he (i : G) : ((regular G).ρ g (EuclideanSpace.single i 1)) i =
      if g = 1 then 1 else 0 := by
    change (EuclideanSpace.single i (1 : ℂ)) (g⁻¹ * i) = _
    rw [EuclideanSpace.single, PiLp.single_apply]
    simp
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, he, sum_const, card_univ, nsmul_eq_mul]
  split_ifs <;> simp

omit [Fintype G] in
lemma SimpleChar.conj_one {χ : G → ℂ} (h : SimpleChar χ) : conj (χ 1) = χ 1 := by
  obtain ⟨d,_,U,_,rfl⟩ := h
  simp

lemma degree_sum {I : Type} [Fintype I] {f : I → G → ℂ} (hf : ∀ i, SimpleChar (f i))
    (hr : ∀ g, (regular G).char g = ∑ i, f i g) :
    ∑ χ ∈ univ.image f, χ 1 ^ 2 = (Fintype.card G : ℂ) := by
  have h1 : ∑ i, f i 1 = (Fintype.card G : ℂ) := by rw [← hr, regular_char, ite_eq_left rfl]
  rw [← h1]
  apply sum_image'
  intro i _
  have h : (Fintype.card G : ℂ) * f i 1 =
      ∑ j, if f j = f i then (Fintype.card G : ℂ) else 0 := by
    calc
      _ = ∑ g, (regular G).char g * conj (f i g) := by
        simp [regular_char,ite_mul,(hf i).conj_one]
      _ = _ := by
        simp_rw [hr,sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => (hf j).orth (hf i)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (Fintype.card G : ℂ)] at h
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h
  rw [sq, eq_comm]
  calc
    _ = ∑ _j ∈ univ.filter (fun j => f j = f i), f i 1 :=
      sum_congr rfl fun j hj => congrFun (mem_filter.mp hj).2 1
    _ = _ := by rw [sum_const,nsmul_eq_mul,← he]

end LogRank.GroupEntropy
