module
public import LogRank.TangentQuantum.Transport
public import LogRank.TangentOptimize.Spec

/-! Operators acting on the unmarked coordinate of a field. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {L R : ℝ}

def marked (U : Type) [Fintype U] (A : Matrix Y Z ℝ) := (1 : Mat U) ⊗ₖ A

lemma marked_op (U : Type) [Fintype U] {A : Matrix Y Z ℝ} (ha : Op A L) :
    Op (marked U A) L := by
  simpa only [marked,one_mul] using (Op.one U).kron ha

omit [Fintype X] [Fintype Y] in
lemma lift_apply (A : Matrix Y Z ℝ) (z : X → U × Z → ℝ) (x : X) :
    liftField A z x = marked U A *ᵥ z x := by
  ext i
  simp [liftField,marked,mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul]

omit [Fintype X] [Fintype Y] in
lemma move_apply (A : X → Matrix Y Z ℝ) (z : X → U × Z → ℝ) (x : X) :
    move A z x = marked U (A x) *ᵥ z x := lift_apply _ _ _

lemma move_bdd {A : X → Matrix Y Z ℝ} {z : X → U × Z → ℝ}
    (ha : ∀ x, 0 < μ x → Op (A x) L) (hz : Bdd μ z R) : Bdd μ (move A z) (L*R) := by
  intro x hx
  rw [move_apply]
  exact (marked_op U (ha _ hx)).eval (hz _ hx)

lemma lift_bdd {A : Matrix Y Z ℝ} {z : X → U × Z → ℝ}
    (ha : Op A L) (hz : Bdd μ z R) : Bdd μ (liftField A z) (L*R) :=
  move_bdd (A := fun _ => A) (fun _ _ => ha) hz

omit [Fintype X] [Fintype U] [Fintype Y] in
lemma lift_sub {A : Matrix Y Z ℝ} (z w : X → U × Z → ℝ) :
    liftField A (fun x => z x - w x) = fun x => liftField A z x - liftField A w x := by
  ext x i
  simp [liftField,mul_sub,Finset.sum_sub_distrib]

end LogRank.TangentOptimize
