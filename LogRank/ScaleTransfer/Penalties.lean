module

public import LogRank.ScaleTransfer.Operators

/-!
# Square roots of sums of Gram forms

Each summand is available for subsequent tests. The identity term
permits an arbitrary Euclidean test at the end of a sequence.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H X : Type} [Fintype H] [DecidableEq H]

def penalty (N : Gauge H) : Mat H := 1 + ∑ j, (N.B j)ᵀ * N.B j

omit [Fintype H] in
lemma penalty_psd (N : Gauge H) : (penalty N).PosSemidef :=
  PosSemidef.one.add (posSemidef_sum _ fun _ _ => gram_psd _)

def penaltyRoot (N : Gauge H) := root (penalty_psd N)

lemma penalty_gram (N : Gauge H) : (penaltyRoot N)ᵀ * penaltyRoot N = penalty N :=
  root_gram _

lemma penalty_quad (N : Gauge H) (x : H → ℝ) :
    quad (penalty N) x = vnorm x^2 + ∑ j, vnorm (N.B j *ᵥ x)^2 := by
  have he : ∀ A B : Mat H, quad (A+B) x = quad A x + quad B x := by
    intro A B
    rw [quad,add_mulVec,dotProduct_add]
    rfl
  simp only [penalty,he,quad_sum,quad_one,quad_gram,vnorm_sq]

lemma penalty_real (N : Gauge H) (x : H → ℝ) :
    vnorm (penaltyRoot N *ᵥ x)^2 = vnorm x^2 + ∑ j, vnorm (N.B j *ᵥ x)^2 := by
  rw [vnorm_sq,← quad_gram,penalty_gram,penalty_quad]

lemma penalty_complex (N : Gauge H) (x : H → ℂ) :
    cnorm (opC (penaltyRoot N) x)^2 = cnorm x^2 + ∑ j, cnorm (opC (N.B j) x)^2 := by
  simp only [cnorm_parts,opC,mul_re,mul_im,penalty_real,sum_add_distrib]
  ring

lemma penalty_dom (N : Gauge H) : Dom 1 ((penaltyRoot N)ᵀ * penaltyRoot N) := by
  rw [penalty_gram]
  intro x
  rw [penalty_quad,quad_one,← vnorm_sq]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

lemma penalty_dom_test (N : Gauge H) (j : N.J) :
    Dom ((N.B j)ᵀ * N.B j) ((penaltyRoot N)ᵀ * penaltyRoot N) := by
  rw [penalty_gram]
  intro x
  rw [penalty_quad,quad_gram,← vnorm_sq]
  exact (single_le_sum (f := fun i => vnorm (N.B i *ᵥ x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (le_add_of_nonneg_left (sq_nonneg _))

lemma Reads.identity_of_dom (v : X → H → ℂ) {A : Mat H} (h : Dom 1 (Aᵀ * A)) :
    Reads (fun x => opC A (v x)) v 1 1 := by
  have hh : Dom ((1 : Mat H)ᵀ * 1) (Aᵀ * A) := by rwa [transpose_one,Matrix.mul_one]
  simpa only [opC_one] using Reads.of_dom v hh

lemma dom_c {A : Mat H} (h : Dom 1 (Aᵀ * A)) (x : H → ℂ) :
    cnorm x ≤ cnorm (opC A x) := by
  apply le_of_sq_le_sq _ (cnorm_nn _)
  have he : ∀ v, vnorm v ^ 2 ≤ vnorm (A *ᵥ v)^2 := by
    intro v
    rw [vnorm_sq,vnorm_sq,← quad_one,← quad_gram]
    exact h _
  rw [cnorm_parts,cnorm_parts,opC,mul_re,mul_im]
  exact add_le_add (he _) (he _)

end LogRank.ScaleTransfer.Coord
