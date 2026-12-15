module
public import LogRank.PPTFlags.Mask

/-!
# Mask composition and tests across arbitrary cuts

The spectator can also be transposed by complementing the mask and
then transposing the entire matrix.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X A I J : Type} {B S R : X → Type}

lemma mix_mix (z w : Mask S) (x y : System A B S) :
    mix z (mix w x y) (mix w y x) = mix (toggle z w) x y := by
  refine Prod.ext rfl ?_
  funext j s
  cases hz : z j s <;> cases hw : w j s <;> simp [mix,toggle,hz,hw]

lemma mix_twice (z : Mask S) (x y : System A B S) :
    mix z (mix z x y) (mix z y x) = x := by
  rw [mix_mix]
  refine Prod.ext rfl ?_
  funext j s
  simp [toggle,mix]

lemma mix_blank (x y : System A B S) : mix (blank S) x y = x := rfl

lemma pt_blank (T : Mat (System A B S)) : partialTranspose (blank S) T = T := rfl

lemma pt_comp (z w : Mask S) (T : Mat (System A B S)) :
    partialTranspose w (partialTranspose z T) = partialTranspose (toggle z w) T := by
  ext x y
  simp only [partialTranspose,of_apply,mix_mix]

lemma pt_twice (z : Mask S) (T : Mat (System A B S)) :
    partialTranspose z (partialTranspose z T) = T := by
  ext x y
  simp only [partialTranspose,of_apply,mix_twice]

lemma pt_hermitian (z : Mask S) {T : Mat (System A B S)} (h : T.IsHermitian) :
    (partialTranspose z T).IsHermitian := by
  ext x y
  exact h.apply (mix z x y) (mix z y x)

lemma Matches.pt {z : Mask S} {e : I × J ≃ System A B S} (h : Matches z e)
    (T : Mat (System A B S)) :
    PPT.pt (T.submatrix e e) = (partialTranspose z T).submatrix e e := by
  ext x y
  exact congrArg₂ T (h x y) (h y x)

/-- Swap the spectator and all sites selected by the mask. -/
def withSpectator (z : Mask S) (T : Mat (System A B S)) : Mat (System A B S) :=
  Matrix.of fun x y => T (y.1,(mix z x y).2) (x.1,(mix z y x).2)

lemma withSpectator_eq (z : Mask S) (T : Mat (System A B S)) :
    withSpectator z T = (partialTranspose (invert z) T)ᵀ := by
  have h (x y : System A B S) : (y.1,(mix z x y).2) = mix (invert z) y x := by
    refine Prod.ext rfl ?_
    funext j s
    cases he : z j s <;> simp [mix,invert,he]
  exact Matrix.ext fun x y => congrArg₂ T (h x y) (h y x)

variable [Fintype A] [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]
  [∀ j, Fintype (B j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

variable {T : Mat (System A B S)}

lemma FullTest.contraction (h : FullTest T) : Contraction T := h.2 (blank S)

lemma FullTest.with_spectator (h : FullTest T) (z : Mask S) :
    Contraction (withSpectator z T) := by
  rw [withSpectator_eq]
  exact herm_transpose (pt_hermitian _ h.1) (h.2 _)

lemma FullTest.test (h : FullTest T) {z : Mask S} {e : I × J ≃ System A B S}
    (he : Matches z e) : Test (T.submatrix e e) := by
  refine ⟨h.1.submatrix _,h.contraction.submatrix e,?_⟩
  rw [he.pt]
  exact (h.2 _).submatrix e

lemma score_reindex (e : I ≃ J) (T M : Mat J) :
    Mirror.readout (T.submatrix e e) (M.submatrix e e) = Mirror.readout T M := by
  rw [Mirror.readout,Mirror.readout,submatrix_mul_equiv,trace_reorder]

lemma partial_pairing (z : Mask S) (T M : Mat (System A B S)) :
    (partialTranspose z T * M).trace = (T * partialTranspose z M).trace := by
  let Y := System A B S
  let f (p : Y × Y) := (mix z p.1 p.2,mix z p.2 p.1)
  have hf : Function.Involutive f :=
    fun _ => Prod.ext (mix_twice z _ _) (mix_twice z _ _)
  let e : Y × Y ≃ Y × Y := ⟨f,f,hf,hf⟩
  have hh := e.sum_comp (fun p => T p.1 p.2 * partialTranspose z M p.2 p.1)
  have he (p : Y × Y) : T (e p).1 (e p).2 * partialTranspose z M (e p).2 (e p).1 =
      partialTranspose z T p.1 p.2 * M p.2 p.1 := by
    change _ * M (mix z (mix z _ _) (mix z _ _)) (mix z (mix z _ _) (mix z _ _)) = _
    rw [mix_twice,mix_twice]
    rfl
  simp only [he,Fintype.sum_prod_type (α₁:=Y) (α₂:=Y)] at hh
  exact hh

end LogRank.PPT.Sites

