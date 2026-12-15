module

public import LogRank.ScaleAlgebra.Invariant

/-!
# Invariance of the sum over all partitions
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} [DecidableEq A] {p : Blocks A}

def moveBlocks (σ : Equiv.Perm A) (p : Blocks A) := p.image (move σ)

@[simp] lemma moveBlocks_cancel (σ : Equiv.Perm A) (p : Blocks A) :
    moveBlocks σ.symm (moveBlocks σ p) = p := by
  simp [moveBlocks,image_image,Function.comp_def]

lemma moveBlocks_packing (σ : Equiv.Perm A) (hp : Packing p) : Packing (moveBlocks σ p) := by
  constructor
  · intro C hc
    obtain ⟨E,he,rfl⟩ := mem_image.mp hc
    obtain ⟨x,hx⟩ := hp.nonempty E he
    exact ⟨σ x,(move_mem _ _ _).mpr hx⟩
  intro C hc D hd hn
  obtain ⟨E,he,rfl⟩ := mem_image.mp hc
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hd
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,rfl⟩ := σ.surjective i
  exact Finset.disjoint_left.mp (hp.disjoint _ he _ hf (fun h => hn (by rw [h])))
    ((move_mem _ _ _).mp hi) ((move_mem _ _ _).mp hj)

lemma coeff_move (n : ℕ) (σ : Equiv.Perm A) (p : Blocks A) :
    coeff n (moveBlocks σ p) = coeff n p := by
  rw [coeff,moveBlocks,prod_image (move_inj σ).injOn,coeff]
  simp only [move,card_map]

variable [Fintype A]

lemma moveBlocks_full (σ : Equiv.Perm A) (hp : p ∈ parts univ) :
    moveBlocks σ p ∈ parts univ := by
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  refine mem_parts.mpr ⟨moveBlocks_packing σ hp,eq_univ_of_forall fun x => ?_⟩
  obtain ⟨i,rfl⟩ := σ.surjective x
  obtain ⟨C,hc,hi⟩ := mem_biUnion.mp (show i ∈ covered p by rw [he]; simp)
  exact subset_covered (show move σ C ∈ moveBlocks σ p from mem_image_of_mem _ hc)
    ((move_mem σ C i).mpr hi)

lemma sum_moveBlocks {T : Type} [AddCommMonoid T] (σ : Equiv.Perm A) (f : Blocks A → T) :
    ∑ p ∈ parts univ, f (moveBlocks σ p) = ∑ p ∈ parts univ, f p := by
  exact sum_bij' (fun p _ => moveBlocks σ p) (fun p _ => moveBlocks σ.symm p)
    (fun _ hp => moveBlocks_full _ hp) (fun _ hp => moveBlocks_full _ hp)
    (fun _ _ => moveBlocks_cancel _ _) (fun p _ => moveBlocks_cancel σ.symm p) (fun _ _ => rfl)

variable {D : Family A W}

lemma Natural.block (hd : Natural D) (σ : Equiv.Perm A) (C : Finset A) (x y : A → W) :
    blockEntry D univ (move σ C) (allWords A W x) (allWords A W y) =
      blockEntry D univ C (allWords A W (permWord W σ x)) (allWords A W (permWord W σ y)) := by
  rw [blockEntry_of_subset _ (subset_univ _),blockEntry_of_subset _ (subset_univ _),
    hd σ C]
  rfl

lemma Natural.tensor (hd : Natural D) (σ : Equiv.Perm A) (p : Blocks A) (x y : A → W) :
    blockTensor D univ (moveBlocks σ p) (allWords A W x) (allWords A W y) =
      blockTensor D univ p (allWords A W (permWord W σ x)) (allWords A W (permWord W σ y)) := by
  rw [blockTensor_apply,moveBlocks,prod_image (move_inj σ).injOn,blockTensor_apply]
  exact prod_congr rfl fun _ _ => hd.block _ _ _ _

theorem Natural.whole_invariant (hd : Natural D) (n : ℕ) : Invariant (whole n D) := by
  intro σ
  ext x y
  simp only [whole,assemble,pull_apply,Matrix.sum_apply]
  conv_rhs => rw [← sum_moveBlocks σ]
  refine sum_congr rfl fun p _ => ?_
  rw [weightedBlock,weightedBlock,Matrix.smul_apply,Matrix.smul_apply,coeff_move,hd.tensor]

end LogRank.ScaleAlgebra
