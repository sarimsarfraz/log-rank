module

public import LogRank.ScaleAlgebra.Selection
public import LogRank.ScaleAlgebra.Cut

/-!
# Putting both crossing supports first in the matrix indices
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {S L : Finset A} {T M : Finset B} {p : Blocks A} {q : Blocks B}

/-- A half of a cut, split according to a crossing support. -/
abbrev halfWords (W : Type) (S L : Finset A) := (Division.remainder S L).words W

/-- The crossing support and the two complementary sets of free slots. -/
abbrev innerSlots (W : Type) (S L : Finset A) :=
  Words W (L ∩ S) × Words W (L ∩ Sᶜ)

abbrev outerSlots (W : Type) (S L : Finset A) :=
  Words W (S \ L) × Words W (Sᶜ \ L)

abbrev partsWord (W : Type) (S L : Finset A) :=
  ((Division.slices L S).words W).prodCongr ((Division.outside L S).words W)

def regroup (W : Type) (S L : Finset A) :
    (A → W) ≃ innerSlots W S L × outerSlots W S L :=
  (cutWords W L).trans (partsWord W S L)

lemma regroup_halves (S L : Finset A) (x : A → W) :
    Equiv.prodProdProdComm _ _ _ _ (regroup W S L x) =
      (halfWords W S L (portionOf S x),halfWords W Sᶜ L (portionOf Sᶜ x)) := rfl

def testTensor (S : Finset A) (T : Finset B) (w : Matrix (Words W S) (Words V T) ℝ)
    (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :=
  via (cutWords W S) (cutWords V T) (w ⊗ₖ v)

def separate (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (G : Matrix (A → W) (B → V) ℝ) :=
  via (regroup W S L).symm (regroup V T M).symm G

def separateHalf (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (w : Matrix (Words W S) (Words V T) ℝ) :=
  via (halfWords W S L).symm (halfWords V T M).symm w

lemma separate_tensor (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    separate S T L M (testTensor S T w v) =
      interleave (separateHalf S T L M w) (separateHalf Sᶜ Tᶜ L M v) := by
  apply via_injective (regroup W S L) (regroup V T M)
  rw [separate,via_cancel']
  ext x y
  rw [via_apply,interleave,Matrix.submatrix_apply,regroup_halves,regroup_halves,kron_entry,
    separateHalf,separateHalf,via_apply,via_apply]
  simp only [Equiv.symm_apply_apply]
  rfl

lemma separate_cut (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (G : Matrix (A → W) (B → V) ℝ) :
    separate S T L M G =
    via (partsWord W S L).symm (partsWord V T M).symm (cutAt L M G) := rfl

def freePair (n : ℕ) (D : Family A W) (S L : Finset A) : Mat (outerSlots W S L) :=
  assemble n D (S \ L) ⊗ₖ assemble n D (Sᶜ \ L)

lemma pull_freePair (n : ℕ) (D : Family A W) (S L : Finset A) (X : Mat (innerSlots W S L)) :
    pull (partsWord W S L) (X ⊗ₖ freePair n D S L) =
      pull ((Division.slices L S).words W) X ⊗ₖ outsideSum n D S L := rfl

lemma pull_sideTerm (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) :
    pull (regroup W S (covered p)).symm (sideTerm n D S p) =
      coeff n p ^ 2 • (acrossBlocks D S p ⊗ₖ freePair n D S (covered p)) := by
  apply pull_injective (regroup W S (covered p))
  rw [pull_cancel',pull_smul]
  unfold regroup
  rw [← pull_comp,pull_freePair,acrossBlocks,pull_cancel',sideTerm,weightedBlock,
    smul_kronecker,pull_smul]

lemma pull_slice [Fintype W] (n : ℕ) {D : Family A W} (d : Admissible D)
    (hp : p ∈ crossings S) :
    Dom (coeff n (sliced S p)^2 • (onSlice D S p ⊗ₖ assemble n D (S \ covered p)))
      (pull (halfWords W S (covered p)).symm (assemble n D S)) := by
  apply pull_dom (halfWords W S (covered p))
  rw [pull_cancel',← smul_kronecker]
  exact retain n d (Division.remainder _ _) (packing_sliced hp) (covered_sliced _ _)

end LogRank.ScaleAlgebra
