module
public import LogRank.AltTuple.Moving

/-! An intertwining map from one matrix block to an arbitrary unitary representation. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open GroupEntropy Sections Interaction.Clifford Matrix Subgroup Real
open scoped Matrix ComplexOrder commutatorElement

variable {G ι κ A : Type} [Group G] [Fintype G] [Fintype ι] [Fintype κ] [Fintype A]
  [DecidableEq ι] [DecidableEq κ] {H : Subgroup G}

/-- Pair a matrix block on the subgroup with inverse translates in the target. -/
def transfer (U : URep G ι) (V : URep H κ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun M := ∑ h : H, (V.mat h * M).trace • U.mat (h:G)⁻¹
  map_add' M N := by simp only [Matrix.mul_add,trace_add,add_smul,sum_add_distrib]
  map_smul' z M := by simp only [Matrix.mul_smul,trace_smul,RingHom.id_apply,smul_sum,smul_smul,
    smul_eq_mul]

lemma transfer_equivariant (U : URep G ι) (V : URep H κ) (g : H) (M : Matrix κ κ ℂ) :
    U.mat g * transfer U V M = transfer U V (V.mat g * M) := by
  simp only [transfer,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_sum,Matrix.mul_smul]
  refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun x => ?_
  change _ = (V.mat (x*g⁻¹) * (V.mat g * M)).trace • U.mat ((x*g⁻¹ : H) : G)⁻¹
  rw [← Matrix.mul_assoc,← map_mul,← map_mul,inv_mul_cancel_right,H.coe_mul,H.coe_inv,_root_.mul_inv_rev,
    inv_inv]

lemma transfer_one (P : Table H A) (U : URep G ι) (a : A) :
    projection P U a = ((P.dim a:ℂ)/Fintype.card H) • transfer U (P.rep a) 1 := by
  simp only [transfer,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_one,projection,Table.chi,URep.chi]

lemma projection_span (P : Table H A) (U : URep G ι) (a : A) {v : Fin (P.dim a) → ℂ}
    (hv : v ≠ 0) (W : Submodule ℂ (Matrix ι ι ℂ))
    (h : ∀ h : H, ∀ M : Matrix ι ι ℂ,
      (∀ g : H, (P.rep a).mat (h⁻¹*g*h) *ᵥ v = v → U.mat g * M = M) → M ∈ W) :
    projection P U a ∈ W := by
  let V := P.rep a
  let N := vecMulVec v (star v)
  have hn : N.trace ≠ 0 := by
    rw [show N = _ from rfl,trace_vecMulVec,dotProduct_comm]
    exact mt dotProduct_star_self_eq_zero.mp hv
  have hz := div_ne_zero hn (P.dim_ne a)
  rw [transfer_one]
  apply W.smul_mem
  apply (W.smul_mem_iff hz).mp
  rw [← map_smul,← Table.averager_eq,URep.averager_apply,map_smul,map_sum]
  apply W.smul_mem
  refine W.sum_mem fun x _ => h x _ ?_
  intro g hg
  rw [transfer_equivariant]
  apply congrArg
  have he : V.mat g *ᵥ (V.mat x *ᵥ v) = V.mat x *ᵥ v := by
    have hh := congrArg (V.mat x).mulVec hg
    change V.mat x *ᵥ V.mat (x⁻¹*g*x) *ᵥ v = V.mat x *ᵥ v at hh
    rwa [mulVec_mulVec,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,map_mul,
      ← mulVec_mulVec] at hh
  change V.mat g * (V.mat x * N * V.mat x⁻¹) = V.mat x * N * V.mat x⁻¹
  unfold N
  rw [← Matrix.mul_assoc,mul_vecMulVec,mul_vecMulVec,he]

end LogRank.AltTuple
