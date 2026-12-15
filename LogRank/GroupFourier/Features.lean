module

public import LogRank.GroupEntropy.TableRestrictions
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Unit vectors for matrix evaluation

The coordinate indexed by (i,j) is the (i,j) entry of the inverse
matrix divided by the square root of its dimension. The Gram kernel is
the normalized character. Inner products are linear in the second slot.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

abbrev Coords (a : A) := Fin (P.dim a) × Fin (P.dim a)
abbrev Space (a : A) := EuclideanSpace ℂ (P.Coords a)
def rootDim (a : A) := Real.sqrt (P.dim a : ℝ)
def theta (a : A) (g : G) : ℂ := P.chi a g / P.dim a

def feat (a : A) (g : G) : P.Space a :=
  WithLp.toLp 2 fun ij => conj ((P.rep a).mat g ij.2 ij.1) / P.rootDim a

lemma rootDim_pos (a : A) : 0 < P.rootDim a := Real.sqrt_pos.mpr (P.dim_pos a)

lemma rootDim_sq (a : A) : (P.rootDim a : ℂ)^2 = (P.dim a : ℂ) := by
  simp only [rootDim, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

@[simp] lemma theta_one (a : A) : P.theta a 1 = 1 := by
  rw [theta, chi_one, div_self (P.dim_ne a)]

lemma feat_apply (a : A) (g : G) (i : P.Coords a) :
    P.feat a g i = conj ((P.rep a).mat g i.2 i.1) / P.rootDim a := rfl

lemma feat_inner (a : A) (g h : G) :
    ⟪P.feat a g, P.feat a h⟫_ℂ = P.theta a (g * h⁻¹) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, sum_comm]
  simp only [theta, chi, URep.chi, map_mul, URep.inv, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply, feat_apply, feat_apply, map_div₀, Complex.conj_ofReal,
    starRingEnd_self_apply, div_mul_div_comm, ← sq, P.rootDim_sq, mul_comm]
  rfl

@[simp] lemma norm_feat (a : A) (g : G) : ‖P.feat a g‖ = 1 := by
  have h := P.feat_inner a g g
  rw [mul_inv_cancel,theta_one,inner_self_eq_norm_sq_to_K] at h
  have he : ‖P.feat a g‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact h
  nlinarith [norm_nonneg (P.feat a g)]

lemma feat_cross {a b : A} (h : a ≠ b) (i : P.Coords a) (j : P.Coords b) :
    ∑ g, conj (P.feat a g i) * P.feat b g j = 0 := by
  simp only [feat_apply, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply, div_mul_div_comm,
    ← sum_div, P.entry_orth_ne h, zero_div]

lemma feat_orth (a : A) (i j : P.Coords a) :
    (∑ g, conj (P.feat a g i) * P.feat a g j) =
      if i = j then (Fintype.card G : ℂ) / P.dim a ^ 2 else 0 := by
  simp only [feat_apply, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply, div_mul_div_comm,
    ← sum_div, P.entry_orth, ← sq, P.rootDim_sq]
  by_cases h : i = j
  · subst j; simp [sq, div_div]
  · have hn : ¬ (i.2 = j.2 ∧ i.1 = j.1) := fun he => h (Prod.ext he.2 he.1)
    rw [ite_eq_right h, ite_eq_right hn, zero_div]

end LogRank.GroupEntropy.Table
