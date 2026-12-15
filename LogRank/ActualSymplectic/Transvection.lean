module

public import LogRank.ActualSymplectic.Form

/-!
# Rank-one symplectic transvections
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

def raw (u : Vec n F) (a : F) : Matrix (n ⊕ n) (n ⊕ n) F :=
  1 + a • vecMulVec u (J n F *ᵥ u)

lemma raw_apply (u : Vec n F) (a : F) (x : Vec n F) :
    raw u a *ᵥ x = x + (a * B x u) • u := by
  rw [raw,add_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec,
    dotProduct_comm]
  ext i
  change x i + a * (u i * B x u) = x i + a * B x u * u i
  ring

lemma raw_mem (u : Vec n F) (a : F) : raw u a ∈ symplecticGroup n F := by
  apply mem_of_B
  intro x y
  simp only [raw_apply,B_add,B_add',B_smul,B_smul',B_self]
  rw [B_swap u y]
  ring

/-- Symplectic transvection in direction u with coefficient a. -/
def T (u : Vec n F) (a : F) : symplecticGroup n F := ⟨_,raw_mem u a⟩

variable (u v x : Vec n F) (a b : F)

lemma act_T : act (T u a) x = x + (a * B x u) • u := raw_apply u a x

@[simp] lemma T_zero : T u 0 = 1 := act_ext fun y => by simp [act_T]

lemma T_mul : T u a * T u b = T u (a+b) := by
  apply act_ext
  intro y
  simp only [act_mul,act_T,B_add,B_smul,B_self,mul_zero,add_zero]
  rw [add_mul,add_smul]
  abel

@[simp] lemma T_inv : (T u a)⁻¹ = T u (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [T_mul,add_neg_cancel,T_zero])

lemma T_rescale : T (a • u) b = T u (a^2*b) := by
  apply act_ext
  intro y
  simp only [act_T,B_smul',smul_smul]
  ring_nf

lemma T_fixed {u x : Vec n F} (a : F) (hx : B x u = 0) :
    act (T u a) x = x := by simp [act_T,hx]

lemma T_move (g : symplecticGroup n F) :
    g * T u a = T (act g u) a * g := by
  apply act_ext
  intro y
  simp only [act_mul,act_T,act_add,act_smul,B_act]

lemma T_conj (g : symplecticGroup n F) :
    g * T u a * g⁻¹ = T (act g u) a := by rw [T_move,mul_inv_cancel_right]

lemma T_commute {u v : Vec n F} (huv : B v u = 0) (a b : F) :
    Commute (T u a) (T v b) := by
  rw [Commute,SemiconjBy,T_move,T_fixed a huv]


end LogRank.ActualSymplectic
