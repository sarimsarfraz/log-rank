module

public import LogRank.GroupEntropy.Unitary
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Projection onto intertwiners

For arbitrary finite unitary matrix representations, the inner product
of their characters counts the dimension of the space of intertwiners.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy.URep

open Finset
open scoped Matrix ComplexConjugate Classical

variable {G ι κ : Type} [Group G] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (U : URep G ι) (V : URep G κ)

/-- Intertwiners from V to U. -/
def inter : Submodule ℂ (Matrix ι κ ℂ) where
  carrier := {M | ∀ g, U.mat g * M = M * V.mat g}
  zero_mem' _ := by simp
  add_mem' {M N} h k g := by rw [Matrix.mul_add,Matrix.add_mul,h g,k g]
  smul_mem' z M h g := by rw [Matrix.mul_smul,Matrix.smul_mul,h g]

theorem mem_inter_iff (M : Matrix ι κ ℂ) :
    M ∈ U.inter V ↔ ∀ g, U.mat g * M = M * V.mat g := Iff.rfl

def act (g : G) : Matrix ι κ ℂ →ₗ[ℂ] Matrix ι κ ℂ where
  toFun M := U.mat g * M * V.mat g⁻¹
  map_add' M N := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' z M := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem act_apply (g : G) (M : Matrix ι κ ℂ) : U.act V g M = U.mat g * M * V.mat g⁻¹ := rfl

theorem act_mul (g h : G) (M : Matrix ι κ ℂ) :
    U.act V (g*h) M = U.act V g (U.act V h M) := by
  simp only [act_apply,map_mul,mul_inv_rev,Matrix.mul_assoc]

theorem act_fixed (M : Matrix ι κ ℂ) :
    M ∈ U.inter V ↔ ∀ g, U.act V g M = M := by
  rw [mem_inter_iff]
  constructor
  · intro h g
    rw [act_apply,h g,Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.mul_one]
  intro h g
  have he := congrArg (fun N => N * V.mat g) (h g)
  simpa only [act_apply,Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.mul_one]
    using he

theorem stdEntry (M : Matrix ι κ ℂ) (i : ι) (j : κ) :
    (Matrix.stdBasis ℂ ι κ).repr M (i,j) = M i j := by
  have h := congrArg (fun N : Matrix ι κ ℂ => N i j) ((Matrix.stdBasis ℂ ι κ).sum_repr M)
  simpa [Matrix.sum_apply,Fintype.sum_prod_type,Matrix.stdBasis_eq_single,
    Matrix.smul_apply,Matrix.single_apply,ite_and] using h

theorem act_entry (g : G) (i j : ι) (k l : κ) :
    U.act V g (Matrix.single j l 1) i k = U.mat g i j * conj (V.mat g k l) := by
  rw [act_apply,Matrix.mul_apply,sum_eq_single_of_mem l (mem_univ _)]
  · rw [Matrix.mul_single_apply_same,mul_one,V.inv,Matrix.conjTranspose_apply]
    rfl
  intro b _ hb
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb,zero_mul]

theorem trace_act (g : G) :
    LinearMap.trace ℂ _ (U.act V g) = U.chi g * conj (V.chi g) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ ι κ)]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,LinearMap.toMatrix_apply,
    Matrix.stdBasis_eq_single,stdEntry,act_entry,chi,map_sum,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

variable [Fintype G]

def averager : Matrix ι κ ℂ →ₗ[ℂ] Matrix ι κ ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, U.act V g

theorem averager_apply (M : Matrix ι κ ℂ) :
    U.averager V M = (Fintype.card G : ℂ)⁻¹ • ∑ g, U.mat g * M * V.mat g⁻¹ := by
  simp only [averager,LinearMap.smul_apply,LinearMap.sum_apply,act_apply]

theorem averager_mem (M : Matrix ι κ ℂ) : U.averager V M ∈ U.inter V := by
  rw [act_fixed]
  intro g
  simp only [averager,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,← act_mul]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft g) (fun h => U.act V h M))

theorem averager_proj : LinearMap.IsProj (U.inter V) (U.averager V) where
  map_mem := U.averager_mem V
  map_id M hM := by
    have h := (U.act_fixed V M).mp hM
    have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [averager,LinearMap.smul_apply,LinearMap.sum_apply,h,sum_const,card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hn,one_smul]

theorem trace_averager :
    LinearMap.trace ℂ _ (U.averager V) =
    (Fintype.card G : ℂ)⁻¹ * ∑ g, U.chi g * conj (V.chi g) := by
  simp only [averager,map_smul,map_sum,trace_act,smul_eq_mul]

theorem char_inner :
    (∑ g, U.chi g * conj (V.chi g)) =
      (Fintype.card G : ℂ) * (Module.finrank ℂ (U.inter V) : ℂ) := by
  rw [← (U.averager_proj V).trace,trace_averager,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end LogRank.GroupEntropy.URep

namespace LogRank.GroupEntropy.URep

open Finset
open scoped Matrix ComplexConjugate Classical

variable {G ι κ : Type} [Group G] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [Fintype G] (U : URep G ι) (V : URep G κ)

theorem trace_averaged (M : Matrix ι ι ℂ) : (U.averager U M).trace = M.trace := by
  have he (g : G) : (U.mat g * M * U.mat g⁻¹).trace = M.trace := by
    rw [Matrix.trace_mul_cycle,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averager_apply,Matrix.trace_smul,Matrix.trace_sum]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ hn]

theorem averager_entry (i j : ι) (k l : κ) :
    (∑ g, U.mat g i j * conj (V.mat g k l)) =
    Fintype.card G * U.averager V (Matrix.single j l 1) i k := by
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [averager,LinearMap.smul_apply,LinearMap.sum_apply,Matrix.smul_apply,
    Matrix.sum_apply,act_entry,smul_eq_mul,mul_inv_cancel_left₀ hn]

end LogRank.GroupEntropy.URep

namespace LogRank.GroupEntropy.Table

open Finset
open scoped Matrix ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

theorem dim_ne (a : A) : (P.dim a : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (P.pos a))

theorem inter_dim (a b : A) :
    Module.finrank ℂ ((P.rep a).inter (P.rep b)) = if a = b then 1 else 0 := by
  have h := P.orth a b
  rw [URep.char_inner] at h
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split
  next he =>
    rw [ite_eq_left he] at h
    exact_mod_cast (mul_left_cancel₀ hn (h.trans (mul_one _).symm))
  next he =>
    rw [ite_eq_right he] at h
    exact_mod_cast ((mul_eq_zero.mp h).resolve_left hn)

theorem schur (a : A) (M : Matrix (Fin (P.dim a)) (Fin (P.dim a)) ℂ)
    (h : ∀ g, (P.rep a).mat g * M = M * (P.rep a).mat g) :
    ∃ c : ℂ, M = c • (1 : Matrix _ _ ℂ) := by
  let J := (P.rep a).inter (P.rep a)
  have hJ : Module.finrank ℂ J = 1 := by simp [J,inter_dim]
  have h1 : (1 : Matrix _ _ ℂ) ∈ J := fun _ => by rw [Matrix.mul_one,Matrix.one_mul]
  have hne : (⟨1,h1⟩ : J) ≠ 0 := by
    intro he
    have hz := congrArg Matrix.trace (congrArg Subtype.val he)
    change Matrix.trace (1 : Matrix (Fin (P.dim a)) (Fin (P.dim a)) ℂ) = Matrix.trace 0 at hz
    rw [Matrix.trace_one,Fintype.card_fin,Matrix.trace_zero] at hz
    exact P.dim_ne a hz
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hJ hne ⟨M,h⟩
  exact ⟨c,congrArg Subtype.val hc.symm⟩

theorem averager_eq (a : A) (M : Matrix (Fin (P.dim a)) (Fin (P.dim a)) ℂ) :
    (P.rep a).averager (P.rep a) M = (M.trace / (P.dim a : ℂ)) • (1 : Matrix _ _ ℂ) := by
  obtain ⟨c,hc⟩ := P.schur a _ ((P.rep a).averager_mem _ M)
  have ht := (P.rep a).trace_averaged M
  rw [hc,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul] at ht
  rw [hc,← ht,mul_div_cancel_right₀ _ (P.dim_ne a)]

theorem inter_zero {a b : A} (h : a ≠ b) :
    (P.rep a).inter (P.rep b) = ⊥ := by
  rw [← Submodule.finrank_eq_zero,P.inter_dim,ite_eq_right h]

theorem entry_orth (a : A) (i j k l : Fin (P.dim a)) :
    (∑ g, (P.rep a).mat g i j * conj ((P.rep a).mat g k l)) =
    if i = k ∧ j = l then (Fintype.card G : ℂ) / (P.dim a : ℂ) else 0 := by
  rw [URep.averager_entry,P.averager_eq,Matrix.smul_apply,smul_eq_mul]
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      simp [div_eq_mul_inv]
    simp [hjl,Matrix.trace]
  simp [hik]

theorem entry_orth_ne {a b : A} (h : a ≠ b) (i j : Fin (P.dim a)) (k l : Fin (P.dim b)) :
    (∑ g, (P.rep a).mat g i j * conj ((P.rep b).mat g k l)) = 0 := by
  rw [URep.averager_entry]
  have he := (P.rep a).averager_mem (P.rep b) (Matrix.single j l 1)
  rw [P.inter_zero h,Submodule.mem_bot] at he
  simp [he]

end LogRank.GroupEntropy.Table
