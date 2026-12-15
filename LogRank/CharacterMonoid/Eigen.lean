module
public import LogRank.CharacterMonoid.Basic
public import LogRank.Interaction.Tensor.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Orders under tensor multiplication

On the eigenspace of a product of commuting operators choose an
eigenvector of the first factor. For a Kronecker product, taking
nonzero slices reads off eigenvalues of the two original matrices.
-/

@[expose] public section
noncomputable section
namespace LogRank.CharacterMonoid
open GroupEntropy Interaction Finset
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open Tensor

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem joint {B C : Matrix ι ι ℂ} {z : ℂ} {v : ι → ℂ}
    (hc : C * B = B * C) (hv : v ≠ 0) (h : B *ᵥ v = z • v) :
    ∃ x : ℂ, ∃ w : ι → ℂ, w ≠ 0 ∧ B *ᵥ w = z • w ∧ C *ᵥ w = x • w := by
  let W := Module.End.eigenspace B.mulVecLin z
  have hw : W ≠ ⊥ := by
    intro e
    have hh : v ∈ W := Module.End.mem_eigenspace_iff.mpr h
    rw [e,Submodule.mem_bot] at hh
    exact hv hh
  have hs : ∀ w ∈ W, C.mulVecLin w ∈ W := by
    intro w hw
    have eq : B *ᵥ w = z • w := Module.End.mem_eigenspace_iff.mp hw
    apply Module.End.mem_eigenspace_iff.mpr
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,← hc]
    rw [← Matrix.mulVec_mulVec,eq,Matrix.mulVec_smul]
  let := Submodule.nontrivial_iff_ne_bot.mpr hw
  let T : Module.End ℂ W := C.mulVecLin.restrict hs
  obtain ⟨x,hx⟩ := T.exists_eigenvalue
  obtain ⟨w,hw'⟩ := hx.exists_hasEigenvector
  exact ⟨x,w.val,fun he => hw'.2 (Subtype.ext he),
    Module.End.mem_eigenspace_iff.mp w.property,congrArg Subtype.val hw'.apply_eq_smul⟩

omit [DecidableEq ι] in
theorem left_slice {B : Matrix ι ι ℂ} {z : ℂ} {v : ι × κ → ℂ} (hv : v ≠ 0)
    (h : (B ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v = z • v) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ B *ᵥ w = z • w := by
  obtain ⟨⟨i,j⟩,hne⟩ := Function.ne_iff.mp hv
  refine ⟨fun k => v (k,j),fun he => hne (congrFun he i),?_⟩
  funext k
  simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply] using congrFun h (k,j)

omit [DecidableEq κ] in
theorem right_slice {B : Matrix κ κ ℂ} {z : ℂ} {v : ι × κ → ℂ} (hv : v ≠ 0)
    (h : ((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ v = z • v) :
    ∃ w : κ → ℂ, w ≠ 0 ∧ B *ᵥ w = z • w := by
  obtain ⟨⟨i,j⟩,hne⟩ := Function.ne_iff.mp hv
  refine ⟨fun k => v (i,k),fun he => hne (congrFun he j),?_⟩
  funext k
  simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply] using congrFun h (i,k)

variable {U : URep G ι} {V : URep G κ} {r s : ℕ}

omit [Fintype G] in
theorem order_tensor (hu : OrderBound U r) (hv : OrderBound V s) :
    OrderBound (U.tensor V) (r*s) := by
  intro g z v hn he
  let B := U.mat g ⊗ₖ (1 : Matrix κ κ ℂ)
  let C := (1 : Matrix ι ι ℂ) ⊗ₖ V.mat g
  have hbc : B * C = (U.tensor V).mat g := by
    unfold B C
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rfl
  have hcb : C * B = (U.tensor V).mat g := by
    unfold B C
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    rfl
  have hc : B * (U.tensor V).mat g = (U.tensor V).mat g * B := by
    exact (congrArg (B * ·) hcb.symm).trans ((Matrix.mul_assoc B C B).symm.trans
      (congrArg (· * B) hbc))
  obtain ⟨x,w,hw,hwz,hwx⟩ := joint hc hn he
  obtain ⟨u,hne,hu'⟩ := left_slice hw hwx
  obtain ⟨hx,hr⟩ := hu g x u hne hu'
  have hx0 : x ≠ 0 := by
    intro h
    have hf := pow_orderOf_eq_one x
    rw [h,zero_pow (show orderOf (0:ℂ) ≠ 0 from h ▸ hx.orderOf_pos.ne')] at hf
    exact zero_ne_one hf
  have hwy : C *ᵥ w = (x⁻¹*z) • w := by
    rw [mul_smul,← hwz,← hcb,← Matrix.mulVec_mulVec,hwx,Matrix.mulVec_smul,inv_smul_smul₀ hx0]
  obtain ⟨d,hd,hd'⟩ := right_slice hw hwy
  obtain ⟨hy,hs⟩ := hv g _ d hd hd'
  have hh : IsOfFinOrder (x*(x⁻¹*z)) ∧ orderOf (x*(x⁻¹*z)) ≤ r*s :=
    ⟨hx.mul hy,(Nat.le_of_dvd (Nat.mul_pos hx.orderOf_pos hy.orderOf_pos)
      (Commute.all x (x⁻¹*z)).orderOf_mul_dvd_mul_orderOf).trans (Nat.mul_le_mul hr hs)⟩
  rwa [mul_inv_cancel_left₀ hx0] at hh

omit [Fintype G] in
theorem order_equiv (he : U.Equivalent V) (hu : OrderBound U r) : OrderBound V r := by
  intro g z v hv h
  obtain ⟨M,N,_,hn,hm⟩ := he
  apply hu g z (M *ᵥ v)
  · intro hh
    have h' := congrArg N.mulVec hh
    rw [Matrix.mulVec_mulVec,hn,Matrix.one_mulVec,Matrix.mulVec_zero] at h'
    exact hv h'
  rw [Matrix.mulVec_mulVec,(URep.mem_inter_iff _ _ _).mp hm g,
    ← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul]

theorem order_same [Nonempty ι] (hi : U.Scalar) (hj : V.Scalar) (he : U.chi = V.chi)
    (hu : OrderBound U r) : OrderBound V r := by
  obtain ⟨T,hT,hn⟩ := has_map U V ((same_iff hi hj).mp he)
  exact order_equiv (URep.equivalent_of_inter hT hn hi hj) hu

theorem order_product {a b c : A} (ha : OrderBound (P.rep a) r) (hb : OrderBound (P.rep b) s)
    (hc : P.chi c = P.chi a * P.chi b) : OrderBound (P.rep c) (r*s) := by
  let : NeZero (P.dim a) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos a)⟩
  let : NeZero (P.dim b) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos b)⟩
  exact order_same (product_iff.mpr ⟨c,hc⟩) (Clifford.scalar P c)
    ((funext fun g => URep.chi_tensor (P.rep a) (P.rep b) g).trans hc.symm) (order_tensor ha hb)

theorem order_triv (P : Table G A) : OrderBound (P.rep P.triv) 1 := by
  have hs : (URep.trivial G).Scalar := by
    rw [Tensor.irreducible_iff]
    simp
  refine order_same hs (Clifford.scalar P _) (funext fun g => by simp) ?_
  intro g z v hv h
  have h1 : (URep.trivial G).mat g = 1 := rfl
  rw [h1,Matrix.one_mulVec] at h
  have he : z = 1 := smul_left_injective ℂ hv (h.symm.trans (one_smul _ _).symm)
  subst z
  simp

end LogRank.CharacterMonoid
