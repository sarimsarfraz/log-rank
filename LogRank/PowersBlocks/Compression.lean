module
public import LogRank.PowersBlocks.Follow

/-!
# Individual spectra and the measured law of a compressed state

The first family Q determines the blocks. Within each block we test
a function of its eigenvalues. The output retains only the second
outcome, even when the first test has many more possible values.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Compression
variable (ρ : State ι) (Q : Measurement α ι)

def block (j : α) := Q.F j * ρ.A * Q.F j

lemma psd (j : α) : (block ρ Q j).PosSemidef := by
  have hh := ρ.psd.conjTranspose_mul_mul_same (Q.F j)
  rw [conjTranspose_eq_transpose_of_trivial,Q.symm] at hh
  exact hh

def spec (j : α) := Spectrum.ofPSD _ (psd ρ Q j)

lemma spec_mat (j : α) : (spec ρ Q j).mat = block ρ Q j := Spectrum.ofPSD_mat _ _

lemma block_quad (j : α) (x : ι → ℝ) : quad (block ρ Q j) x = quad ρ.A (Q.F j *ᵥ x) := by
  rw [← quad_compress,Q.symm,block]

lemma block_comm (j : α) : Q.F j * (spec ρ Q j).mat = (spec ρ Q j).mat * Q.F j := by
  rw [spec_mat,block,← Matrix.mul_assoc,← Matrix.mul_assoc,Q.idem,Matrix.mul_assoc _ (Q.F j),
    Q.idem]

lemma mass (j : α) : ∑ i, (spec ρ Q j).v i = Q.mass ρ j := by
  rw [← Spectrum.trace,spec_mat,block,trace_mul_comm _ (Q.F j),← Matrix.mul_assoc,Q.idem]
  rfl

lemma total : ∑ j, ∑ i, (spec ρ Q j).v i = 1 := by
  simp_rw [mass]
  exact Q.mass_total ρ

def law : Law (α × ι) where
  mass p := (spec ρ Q p.1).v p.2
  nn p := (spec ρ Q p.1).nn _
  total := by rw [Fintype.sum_prod_type]; exact total ρ Q

lemma law_apply (j : α) (i : ι) : law ρ Q (j,i) = (spec ρ Q j).v i := rfl

variable [DecidableEq β] (g : α → ℝ → β)

def decision : Follow Q β where
  M j := (spec ρ Q j).measure (g j ∘ (spec ρ Q j).v)
  comm j b := (spec ρ Q j).commute (block_comm ρ Q j) (fun t => if g j t = b then 1 else 0)

def test := (decision ρ Q g).result

lemma test_mass (b : β) : (test ρ Q g).mass ρ b =
    ∑ j, ∑ i, if g j ((spec ρ Q j).v i) = b then (spec ρ Q j).v i else 0 := by
  rw [test,Follow.mass]
  refine sum_congr rfl fun j _ => ?_
  rw [← block,← spec_mat]
  exact (spec ρ Q j).trace_band (g j ∘ (spec ρ Q j).v) b

lemma test_law : (test ρ Q g).law ρ = (law ρ Q).push (fun p => g p.1 ((law ρ Q) p)) := by
  apply Law.ext
  intro b
  rw [Law.push_apply,Law.E,Fintype.sum_prod_type]
  refine (test_mass ρ Q g b).trans (sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_)
  by_cases h : g j ((spec ρ Q j).v i) = b <;> simp [law_apply,h]

lemma test_quad (b : β) (x : ι → ℝ) (c : α → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (he : ∀ j t, 0 ≤ t → g j t = b → 1 ≤ c j * t) :
    quad ((test ρ Q g).F b) x ≤ ∑ j, c j * quad (block ρ Q j) x := by
  rw [test,Follow.quad_op]
  refine sum_le_sum fun j _ => ?_
  refine ((spec ρ Q j).le_band (g j ∘ (spec ρ Q j).v) b (Q.F j *ᵥ x) (hc j)
    (fun i => he j _ ((spec ρ Q j).nn i))).trans_eq ?_
  rw [spec_mat,block_quad,block_quad,mulVec_mulVec,Q.idem]

end Compression
end LogRank.PowersBlocks
