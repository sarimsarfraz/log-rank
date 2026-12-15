module

public import LogRank.ScaleAlgebra.Grid
public import LogRank.ScaleAlgebra.Cross

/-!
# Marginals of products of the crossing blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]
  {E L U C S : Finset A} {p : Blocks A} {D : Family A W}

/-- The squares of all operators are obtained by tracing one matrix. -/
def Derived (D : Family A W) (Z : Mat (A → W)) : Prop := ∀ C, D C * D C = marginal C Z

def marginals (Z : Mat (A → W)) : Family A W := fun C => marginal C Z

lemma blockTensor_square {Z : Mat (A → W)} (hz : Derived D Z) (hp : Packing p)
    (he : covered p = E) :
    blockTensor D E p * blockTensor D E p = blockTensor (marginals Z) E p := by
  rw [blockTensor_mul D hp he]
  exact congrArg (fun d => blockTensor d E p) (funext hz)

private lemma ptr_empty (h : Division (∅ : Finset A) ∅ ∅) (D : Family A W) :
    ptr (pull (h.words W).symm (blockTensor D ∅ ∅)) = blockTensor D ∅ ∅ := by
  rw [blockTensor_empty,pull_one,← one_kronecker_one,ptr_kron,trace_one]
  have ht : Fintype.card (Words W (∅ : Finset A)) = 1 := by simp [Words]
  rw [ht,Nat.cast_one,one_smul]

/-- Product partial traces commute with slicing the blocks. -/
theorem ptr_blocks (Z : Mat (A → W)) (hp : p ∈ crossings S)
    (h : Division E L U) (he : covered p = E) (hl : E ∩ S = L) (hu : E ∩ Sᶜ = U) :
    ptr (pull (h.words W).symm (blockTensor (marginals Z) E p)) =
      blockTensor (marginals Z) U (sliced Sᶜ p) := by
  induction p using Finset.induction_on generalizing E L U with
  | empty =>
    rw [covered_empty] at he
    subst E
    rw [empty_inter] at hl hu
    subst L U
    rw [show sliced Sᶜ ∅ = ∅ by simp [sliced]]
    exact ptr_empty h _
  | @insert C p hc ih =>
    obtain ⟨hm,hp',hd⟩ := insert_crossings hc hp
    have v : Division E C (covered p) := ⟨hd,(covered_insert _ _).symm.trans he⟩
    have hl' := slice_division v S hl
    have hu' := slice_division v Sᶜ hu
    have hr : Division (covered p) (covered (sliced S p)) (covered (sliced Sᶜ p)) := by
      rw [covered_sliced,covered_sliced]
      exact Division.slices _ _
    have hh := ih hp' hr rfl (covered_sliced _ _).symm (covered_sliced _ _).symm
    rw [blockTensor_insert _ v ((mem_crossings.mp hp).1.nonempty C (mem_insert_self _ _)),
      h.ptr_combine v hl' hu' (Division.slices C S) hr,hh,
      sliced_insert,blockTensor_insert _ hu' hm.2]
    exact congrArg (fun X => hu'.combine X _) (marginal_right (Division.slices C S) Z)

lemma ptr_blocks_left (Z : Mat (A → W)) (hp : p ∈ crossings S)
    (h : Division E L U) (he : covered p = E) (hl : E ∩ S = L) (hu : E ∩ Sᶜ = U) :
    ptr (turn (pull (h.words W).symm (blockTensor (marginals Z) E p))) =
      blockTensor (marginals Z) L (sliced S p) := by
  rw [Division.turn_words]
  simpa only [compl_compl] using ptr_blocks Z (crossings_compl hp) h.symm he hu
    (by simpa only [compl_compl])

def acrossBlocks (D : Family A W) (S : Finset A) (p : Blocks A) :=
  pull ((Division.slices (covered p) S).words W).symm (blockTensor D (covered p) p)

def onSlice (D : Family A W) (S : Finset A) (p : Blocks A) :=
  blockTensor D (covered p ∩ S) (sliced S p)

lemma acrossBlocks_pd (d : Admissible D) (hp : Packing p) (S : Finset A) :
    (acrossBlocks D S p).PosDef := pull_pd _ (blockTensor_pd d hp rfl)

lemma onSlice_pd (d : Admissible D) (hp : p ∈ crossings S) :
    (onSlice D S p).PosDef := blockTensor_pd d (packing_sliced hp) (covered_sliced _ _)

/-- For a family derived from one full density, both marginal inequalities
are in fact equalities for every product of crossing blocks. -/
theorem across_marginals (d : Admissible D) {Z : Mat (A → W)} (hz : Derived D Z)
    (hp : p ∈ crossings S) :
    MarginalBound (acrossBlocks D S p) (onSlice D S p) (onSlice D Sᶜ p) := by
  have h := (mem_crossings.mp hp).1
  have hsym := symm_of_psd (acrossBlocks_pd d h S).posSemidef
  constructor
  · rw [hsym,acrossBlocks,← pull_mul,blockTensor_square hz h rfl,
      ptr_blocks_left Z hp _ rfl rfl rfl,onSlice,
      blockTensor_square hz (packing_sliced hp) (covered_sliced _ _)]
    exact Dom.refl _
  rw [hsym,acrossBlocks,← pull_mul,blockTensor_square hz h rfl,
    ptr_blocks Z hp _ rfl rfl rfl,onSlice,
    blockTensor_square hz (packing_sliced (crossings_compl hp)) (covered_sliced _ _)]
  exact Dom.refl _

variable [Nonempty (A → W)] [DecidableEq W] {Z : Mat (A → W)}

/-- The operator at each subset is the positive root of the marginal. -/
def derivedFamily (hz : Z.PosDef) : Family A W :=
  fun C => root (marginal_pd C hz).posSemidef

lemma derived_family (hz : Z.PosDef) : Derived (derivedFamily hz) Z :=
  fun _ => root_mul _

lemma derived_admissible (hz : Z.PosDef) (ht : Z.trace ≤ 1) :
    Admissible (derivedFamily hz) :=
  ⟨fun _ => root_pd (marginal_pd _ hz),fun C =>
    (root_ball (marginal_pd C hz).posSemidef (by rw [marginal_trace]; exact ht)).2⟩

#print axioms across_marginals

end LogRank.ScaleAlgebra
