module

public import LogRank.ComponentTest.Fix
public import LogRank.Interaction.Clifford.Pairing

/-!
# Orthogonality of translated isotypic characters
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G Q ι κ A : Type} [Group G] [Group Q]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {φ : G →* Q} {K : Subgroup G} {L : Subgroup Q} {U : URep G ι} {V : URep G κ}

variable {H : Subgroup G} [Fintype G] [H.Normal] [Fintype A]
    (P : Table H A) (U : URep G ι) (V : URep G κ)

/-- Coefficients of the central isotypic idempotent. -/
def weight (a : A) (x : H) : ℂ :=
  ((P.dim a:ℂ) / Fintype.card H) * P.chi a x

omit [H.Normal] in
lemma weight_projection (a : A) :
    ∑ h : H, weight P a h • U.mat (h:G)⁻¹ = projection P U a := by
  simp only [weight,projection,Finset.smul_sum,smul_smul]

omit [H.Normal] in
lemma weight_right (a : A) :
    ∑ h : H, conj (weight P a h) • U.mat (h:G) = projection P U a := by
  rw [← weight_projection]
  refine Fintype.sum_equiv (Equiv.inv H) _ _ fun h => ?_
  change _ = weight P a h⁻¹ • U.mat ((h⁻¹:H):G)⁻¹
  rw [weight,weight,map_mul,map_div₀,map_natCast,map_natCast,Table.chi,URep.chi_inv,H.coe_inv,inv_inv]

lemma partial_eq (a : A) (g : G) :
    (isotypic P U).partialChar a g = ∑ k : H, weight P a k * U.chi (g*(k:G)⁻¹) := by
  change (U.mat g * projection P U a).trace = _
  rw [← weight_projection,Matrix.mul_sum,Matrix.trace_sum]
  exact sum_congr rfl fun k _ => by rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,← map_mul]; rfl

lemma partial_orth {a b : A} (hne : a ≠ b) (g : G) :
    ∑ k : H, weight P a k * conj ((isotypic P U).partialChar b (g*k)) = 0 := by
  have he : (U.mat g * projection P U a * projection P U b).trace = 0 := by
    rw [Matrix.mul_assoc,projection_orthogonal P U hne,Matrix.mul_zero,Matrix.trace_zero]
  rw [← weight_right P U a,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum] at he
  have he' := congrArg (conj : ℂ → ℂ) he
  rw [map_sum,map_zero] at he'
  refine Eq.trans (sum_congr rfl fun k _ => ?_) he'
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,map_mul,
    starRingEnd_self_apply,← map_mul]
  rfl

/-- Distinct isotypic pieces are orthogonal on every translate of the subgroup. -/
theorem translate_orth {a b : A} (hne : a ≠ b) (g : G) :
    ∑ h : H, (isotypic P U).partialChar a (g*h) *
      conj ((isotypic P V).partialChar b (g*h)) = 0 := by
  simp only [partial_eq P U,Finset.sum_mul]
  rw [sum_comm]
  have shift (k : H) :
      (∑ h : H, weight P a k * U.chi (g*h*(k:G)⁻¹) *
        conj ((isotypic P V).partialChar b (g*h))) =
      ∑ x : H, U.chi (g*x) * (weight P a k * conj ((isotypic P V).partialChar b (g*x*k))) := by
    symm
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun x => ?_
    change _ = weight P a k * U.chi (g*((x*k:H):G)*(k:G)⁻¹) *
      conj ((isotypic P V).partialChar b (g*((x*k:H):G)))
    rw [H.coe_mul,← mul_assoc g,mul_inv_cancel_right]
    ring
  simp only [shift]
  rw [sum_comm]
  exact sum_eq_zero fun x _ => by rw [← Finset.mul_sum,partial_orth P V hne,mul_zero]

end LogRank.ComponentTest
