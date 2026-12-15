module
public import LogRank.PPTInfinite.Probe

/-! Quadratic identities for local vector probes. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


def basis (b : B) (i : B) : ℂ := if b = i then 1 else 0

def mixed (v w : B → ℂ) (N : Mat (A × B)) : Mat A :=
  Matrix.of fun x y => ∑ b, ∑ c, v b * N (x,b) (y,c) * conj (w c)

omit [Fintype A]

lemma mixed_basis (M : Mat (A × B)) (i j : A) (b c : B) :
    mixed (basis b) (basis c) M i j = M (i,b) (j,c) := by
  simp only [mixed,basis,of_apply,apply_ite (starRingEnd ℂ),map_one,map_zero,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true,ite_mul,one_mul,zero_mul]

lemma probe_basis (M : Mat (A × B)) (i j : A) (b : B) :
    probe (basis b) M i j = M (i,b) (j,b) := mixed_basis M i j b b

lemma probe_add (M : Mat (A × B)) (v w : B → ℂ) :
    probe (v+w) M + probe (v-w) M = (2:ℝ) • (probe v M + probe w M) := by
  ext i j
  simp only [probe,of_apply,Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.sub_apply,
    map_add,map_sub,← sum_add_distrib,Complex.real_smul,Complex.ofReal_ofNat,Finset.mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

lemma probe_scale (M : Mat (A × B)) (v : B → ℂ) (r : ℂ) :
    probe (r • v) M = (‖r‖^2:ℝ) • probe v M := by
  ext i j
  simp only [probe,of_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,map_mul,Complex.real_smul,
    Complex.sq_norm,← Complex.mul_conj,Finset.mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

lemma polar (M : Mat (A × B)) (v w : B → ℂ) :
    (4:ℂ) • mixed v w M = probe (v+w) M - probe (v-w) M +
      Complex.I • (probe (v+Complex.I • w) M - probe (v-Complex.I • w) M) := by
  ext i j
  simp only [probe,mixed,of_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_add,map_sub,map_mul,Complex.conj_I,
    Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  ring_nf
  rw [Complex.I_sq]
  ring

end LogRank.PPT.Site
