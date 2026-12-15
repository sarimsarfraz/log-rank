module

public import LogRank.ScaleAlgebra.Exchange

/-!
# Restricting a word to two sets of tensor positions
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B C W V : Type}

/-- Slots in a disjoint union give a pair of tensor words. -/
def splitWord (W : Type) (e : B ⊕ C ≃ A) : (A → W) ≃ (B → W) × (C → W) :=
  (Equiv.arrowCongr e.symm (Equiv.refl W)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

lemma splitWord_apply (e : B ⊕ C ≃ A) (x : A → W) :
    splitWord W e x = (fun i => x (e (.inl i)),fun i => x (e (.inr i))) := rfl

lemma splitWord_symm_left (e : B ⊕ C ≃ A) (x : B → W) (y : C → W) (i : B) :
    (splitWord W e).symm (x,y) (e (.inl i)) = x i := by
  have ht := (splitWord W e).apply_symm_apply (x,y)
  exact congrFun (congrArg Prod.fst ht) i

lemma splitWord_symm_right (e : B ⊕ C ≃ A) (x : B → W) (y : C → W) (i : C) :
    (splitWord W e).symm (x,y) (e (.inr i)) = y i := by
  have ht := (splitWord W e).apply_symm_apply (x,y)
  exact congrFun (congrArg Prod.snd ht) i

/-- Permute slots of a pair of tensor words. -/
def shuffle (W : Type) (σ : Equiv.Perm (A ⊕ A)) : Equiv.Perm ((A → W) × (A → W)) :=
  let e := Equiv.sumArrowEquivProdArrow A A W
  e.symm.trans ((Equiv.arrowCongr σ.symm (Equiv.refl W)).trans e)

lemma shuffle_apply (σ : Equiv.Perm (A ⊕ A)) (x y : A → W) :
    shuffle W σ (x,y) =
      (fun i => Sum.elim x y (σ (.inl i)),fun i => Sum.elim x y (σ (.inr i))) := rfl

lemma shuffle_mul (σ τ : Equiv.Perm (A ⊕ A)) (x : (A → W) × (A → W)) :
    shuffle W (σ * τ) x = shuffle W τ (shuffle W σ x) := by
  let e := Equiv.sumArrowEquivProdArrow A A W
  change e _ = e ((e.symm (e _)) ∘ _)
  rw [Equiv.symm_apply_apply]
  rfl

lemma shuffle_parallel (p : Equiv.Perm A × Equiv.Perm A) (x : (A → W) × (A → W)) :
    shuffle W (parallel p) x = (x.1 ∘ p.1,x.2 ∘ p.2) := rfl

abbrev Words (W : Type) (S : Finset A) := ↥S → W

variable [Fintype A] [DecidableEq A]

/-- Canonical decomposition of all slots as a chosen set and its complement. -/
def halves (S : Finset A) : ↥S ⊕ ↥(Sᶜ) ≃ A :=
  let e : ↥(Sᶜ) ≃ {i // i ∉ S} :=
    ⟨fun i => ⟨i.val,mem_compl.mp i.property⟩,
      fun i => ⟨i.val,mem_compl.mpr i.property⟩,fun _ => rfl,fun _ => rfl⟩
  (Equiv.sumCongr (Equiv.refl ↥S) e).trans (Equiv.sumCompl (· ∈ S))

lemma halves_inl (S : Finset A) (i : S) : halves S (.inl i) = i.val := rfl

lemma halves_inr (S : Finset A) (i : ↥(Sᶜ)) : halves S (.inr i) = i.val := rfl

abbrev cutWords (W : Type) (S : Finset A) :
    (A → W) ≃ Words W S × Words W (Sᶜ) := splitWord W (halves S)

lemma cutWords_apply (S : Finset A) (x : A → W) :
    cutWords W S x = (fun i => x i.val,fun i => x i.val) := rfl

lemma exchange_cut_left (S : Finset A) (x y : A → W) :
    cutWords W S (shuffle W (exchange S) (x,y)).1 =
      ((cutWords W S x).1,(cutWords W S y).2) := by
  apply Prod.ext
  · funext i
    simp [cutWords_apply,shuffle_apply,exchange_left]
  · funext i
    simp [cutWords_apply,shuffle_apply,exchange_left,mem_compl.mp i.property]

lemma exchange_cut_right (S : Finset A) (x y : A → W) :
    cutWords W S (shuffle W (exchange S) (x,y)).2 =
      ((cutWords W S y).1,(cutWords W S x).2) := by
  apply Prod.ext
  · funext i
    simp [cutWords_apply,shuffle_apply,exchange_right]
  · funext i
    simp [cutWords_apply,shuffle_apply,exchange_right,mem_compl.mp i.property]

variable [Fintype B] [DecidableEq B]

/-- Separate the two parts of a cut, on each side of a matrix. -/
def cutAt (S : Finset A) (T : Finset B) (F : Matrix (A → W) (B → V) ℝ) :
    Matrix (Words W S × Words W (Sᶜ)) (Words V T × Words V (Tᶜ)) ℝ :=
  F.submatrix (cutWords W S).symm (cutWords V T).symm

lemma cutAt_apply (S : Finset A) (T : Finset B) (F : Matrix (A → W) (B → V) ℝ)
    (x : A → W) (y : B → V) :
    cutAt S T F (cutWords W S x) (cutWords V T y) = F x y := by
  rw [cutAt,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end LogRank.ScaleAlgebra
