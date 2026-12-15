module

public import LogRank.ScaleAlgebra.Consistency
public import LogRank.ScaleAlgebra.Average

/-!
# Permuting tensor slots and taking marginals
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V : Type} {C : Finset A} {σ : Equiv.Perm A}

def permWord (W : Type) (σ : Equiv.Perm A) : Equiv.Perm (A → W) :=
  Equiv.arrowCongr σ.symm (Equiv.refl W)

lemma permWord_apply (σ : Equiv.Perm A) (x : A → W) : permWord W σ x = x ∘ σ := rfl

lemma permWord_mul (σ τ : Equiv.Perm A) :
    permWord W (σ * τ) = (permWord W σ).trans (permWord W τ) := Equiv.ext fun _ => rfl

/-- Invariance under simultaneous permutation of the row and column slots. -/
def Invariant (Z : Mat (A → W)) : Prop := ∀ σ, pull (permWord W σ) Z = Z

lemma BiSymmetric.via_eq {F : Matrix (A → W) (B → V) ℝ} (hf : BiSymmetric F)
    (σ : Equiv.Perm A) (τ : Equiv.Perm B) : via (permWord W σ) (permWord V τ) F = F :=
  Matrix.ext fun _ _ => hf _ _ _ _

lemma BiSymmetric.scale {F : Matrix (A → W) (B → V) ℝ} (hf : BiSymmetric F) (a : ℝ) :
    BiSymmetric (a • F) := by
  intro x y σ τ
  rw [Matrix.smul_apply,hf,Matrix.smul_apply]

lemma Invariant.inv [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    {Z : Mat (A → W)} (hz : Invariant Z) : Invariant Z⁻¹ := by
  intro σ
  rw [pull_inv,hz]

lemma BiSymmetric.action [Fintype A] [DecidableEq A] [Fintype W]
    [Fintype B] [DecidableEq B] [Fintype V] {F : Matrix (A → W) (B → V) ℝ}
    (hf : BiSymmetric F) {P : Mat (A → W)} {Q : Mat (B → V)}
    (hp : Invariant P) (hq : Invariant Q) : BiSymmetric (act P Q F) := by
  intro x y σ τ
  change via (permWord W σ) (permWord V τ) (act P Q F) x y = _
  rw [via_act,hp,hq,hf.via_eq]

def move (σ : Equiv.Perm A) (C : Finset A) := C.map σ.toEmbedding

@[simp] lemma move_mem (σ : Equiv.Perm A) (C : Finset A) (x : A) :
    σ x ∈ move σ C ↔ x ∈ C := by simp [move]

@[simp] lemma move_cancel (σ : Equiv.Perm A) (C : Finset A) :
    move σ.symm (move σ C) = C := by
  ext x
  exact (show x ∈ move σ.symm (move σ C) ↔ σ x ∈ move σ C by simp [move]).trans
    (move_mem σ C x)

lemma move_inj (σ : Equiv.Perm A) : Function.Injective (move σ) :=
  Function.LeftInverse.injective (move_cancel σ)

def piece (σ : Equiv.Perm A) (C : Finset A) : ↥C ≃ ↥(move σ C) :=
  Equiv.subtypeEquiv σ fun i => (move_mem σ C i).symm

def pieceWords (W : Type) (σ : Equiv.Perm A) (C : Finset A) :
    Words W (move σ C) ≃ Words W C :=
  Equiv.arrowCongr (piece σ C).symm (Equiv.refl W)

lemma piece_portion (σ : Equiv.Perm A) (C : Finset A) (x : A → W) :
    pieceWords W σ C (portionOf (move σ C) x) = portionOf C (x ∘ σ) := rfl

/-- Equivariance of a family of operators indexed by subsets of slots. -/
def Natural (D : Family A W) : Prop :=
  ∀ σ C, D (move σ C) = pull (pieceWords W σ C) (D C)

variable [Fintype A] [DecidableEq A]

def restPiece (σ : Equiv.Perm A) (C : Finset A) : ↥(Cᶜ) ≃ ↥(move σ C)ᶜ :=
  Equiv.subtypeEquiv σ fun i => by simp only [mem_compl,move_mem]

def restWords (W : Type) (σ : Equiv.Perm A) (C : Finset A) :
    Words W (move σ C)ᶜ ≃ Words W Cᶜ :=
  Equiv.arrowCongr (restPiece σ C).symm (Equiv.refl W)

lemma piece_cut (σ : Equiv.Perm A) (C : Finset A) :
    ((cutWords W (move σ C)).trans ((pieceWords W σ C).prodCongr (restWords W σ C))).trans
      (cutWords W C).symm = permWord W σ := by
  ext x i
  apply congrFun _ i
  apply (cutWords W C).injective
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

variable [Fintype W] {Z : Mat (A → W)}

lemma Invariant.marginals (hz : Invariant Z) : Natural (marginals Z) := by
  intro σ C
  have he : pull (cutWords W (move σ C)).symm Z =
      pull ((pieceWords W σ C).prodCongr (restWords W σ C)) (pull (cutWords W C).symm Z) := by
    apply pull_injective (cutWords W (move σ C))
    rw [pull_cancel',pull_comp,pull_comp,piece_cut,hz]
  unfold ScaleAlgebra.marginals marginal
  rw [he,turn_pull,ptr_pull]

lemma Invariant.derived [Nonempty (A → W)] [DecidableEq W] (hz : Invariant Z) (hp : Z.PosDef) :
    Natural (derivedFamily hp) := by
  intro σ C
  apply square_unique (root_psd _) (pull_psd _ (root_psd _))
  rw [← pull_mul,root_mul,root_mul]
  exact hz.marginals _ _

end LogRank.ScaleAlgebra
