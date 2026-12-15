module

public import LogRank.ScaleAlgebra.Blocks

/-!
# Assembling the partition weights and retaining specified blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder Matrix.Norms.Frobenius

variable {A W : Type} [DecidableEq A] {E L U : Finset A} {p q : Blocks A}

def weightedBlock (n : ℕ) (D : Family A W) (E : Finset A) (p : Blocks A) :=
  coeff n p ^ 2 • blockTensor D E p

lemma term_union (n : ℕ) (D : Family A W) (h : Division E L U)
    (hl : covered p = L) (hu : covered q = U) (hp : Packing p) :
    weightedBlock n D E (p ∪ q) = h.combine (weightedBlock n D L p) (weightedBlock n D U q) := by
  have hd : Disjoint p q := packing_disjoint hp (by rw [hl,hu]; exact h.disj)
  unfold weightedBlock
  rw [blockTensor_union D h hl hu hp,coeff_union n hd,mul_pow]
  ext
  simp only [Matrix.smul_apply,Division.combine_apply,smul_eq_mul]
  ring

lemma Division.diff (h : Division E L U) : E \ L = U := by
  rw [← h.join,union_sdiff_cancel_left h.disj]

variable [Fintype A]

def assemble (n : ℕ) (D : Family A W) (E : Finset A) :=
  ∑ p ∈ parts E, weightedBlock n D E p

def whole (n : ℕ) (D : Family A W) :=
  pull (allWords A W) (assemble n D univ)

lemma assemble_empty (n : ℕ) (D : Family A W) [DecidableEq (Words W (∅ : Finset A))] :
    assemble n D ∅ = 1 := by simp [assemble,parts_empty,weightedBlock]

lemma parts_nonempty (E : Finset A) : (parts E).Nonempty := by
  rcases E.eq_empty_or_nonempty with rfl|h
  · exact ⟨∅,mem_parts.mpr ⟨packing_empty,covered_empty⟩⟩
  exact ⟨{E},mem_parts.mpr ⟨packing_single h,covered_single E⟩⟩

lemma assembled_containing (n : ℕ) (D : Family A W) (h : Division E L U)
    (hp : Packing p) (he : covered p = L) :
    ∑ r ∈ parts E with p ⊆ r, weightedBlock n D E r =
      h.combine (weightedBlock n D L p) (assemble n D U) := by
  have hh : covered p ⊆ E := he ▸ h.left
  rw [sum_containing hp hh,he,h.diff,assemble,Division.combine,kron_sum_right,pull_sum]
  exact sum_congr rfl fun q hq => term_union n D h he (mem_parts.mp hq).2 hp

variable [Fintype W] {D : Family A W}

lemma term_pd (n : ℕ) (h : Admissible D) (hp : p ∈ parts E) :
    (weightedBlock n D E p).PosDef := by
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  exact (blockTensor_pd h hp he).smul (pow_pos (coeff_pos _ _) _)

lemma assemble_pd (n : ℕ) (h : Admissible D) (E : Finset A) :
    (assemble n D E).PosDef := posDef_sum (parts_nonempty E) fun _ hp => term_pd n h hp

lemma whole_pd (n : ℕ) (h : Admissible D) :
    (whole n D).PosDef := pull_pd _ (assemble_pd _ h _)

lemma assemble_bound (n : ℕ) (h : Admissible D) (E : Finset A) :
    fnorm (assemble n D E) ≤ budget E.card := by
  rw [assemble,fnorm_eq_norm]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mass_bound n E))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  rw [← fnorm_eq_norm,weightedBlock,fnorm_scale,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (blockTensor_bound h hp he)

lemma whole_bound (n : ℕ) (h : Admissible D) :
    fnorm (whole n D) ≤ budget (Fintype.card A) := by
  rw [whole,pull,fnorm_via,← card_univ]
  exact assemble_bound _ h _

lemma retain (n : ℕ) (d : Admissible D) (h : Division E L U)
    (hp : Packing p) (he : covered p = L) :
    Dom (h.combine (weightedBlock n D L p) (assemble n D U)) (assemble n D E) := by
  rw [← assembled_containing n D h hp he,assemble]
  intro v
  rw [quad_sum,quad_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ =>
    quad_nonneg (term_pd n d hq).posSemidef v

lemma retain_single (n : ℕ) (d : Admissible D) (h : Division E L U) (hl : L.Nonempty) :
    Dom (h.combine (blockWeight n L.card ^ 2 • D L) (assemble n D U))
      (assemble n D E) := by
  simpa only [weightedBlock,coeff_single,blockTensor_single] using
    retain n d h (packing_single hl) (covered_single L)

lemma retain_empty (n : ℕ) (d : Admissible D) (h : Division E ∅ U) :
    Dom (h.combine (1 : Mat (Words W (∅ : Finset A))) (assemble n D U))
      (assemble n D E) := by
  simpa only [weightedBlock,coeff_empty,blockTensor_empty,one_pow,one_smul] using
    retain n d h packing_empty covered_empty

end LogRank.ScaleAlgebra
