module
public import LogRank.TangentQuantum.Scaled

/-! Tensoring and postcomposing an admissible map. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def attach (B : Matrix (U × V) E ℝ) (S : Type) [Fintype S] [DecidableEq S] :
    Matrix (U × V × S) (E × S) ℝ :=
  push (Equiv.prodAssoc U V S) * (B ⊗ₖ (1 : Mat S))

def after [DecidableEq U] (A : Matrix Y V ℝ) (B : Matrix (U × V) E ℝ) :
    Matrix (U × Y) E ℝ := ((1 : Mat U) ⊗ₖ A) * B

variable {T L : ℝ} {B : Matrix (U × V) E ℝ}

lemma attach_op (S : Type) [Fintype S] [DecidableEq S] (h : Op B L) :
    Op (attach B S) L := by
  unfold attach
  simpa only [mul_one] using
    (Op.push (Equiv.prodAssoc U V S).injective).on_left (h.kron (Op.one S))

lemma attach_tilt (S : Type) [Fintype S] [DecidableEq S] (B : Matrix (U × V) E ℝ) :
    tilt (attach B S) =
    (tilt B ⊗ₖ (1 : Mat S)) * push (Equiv.prodAssoc U E S).symm := by
  ext i j
  rw [mul_push_apply, kron_entry]
  simp only [tilt, attach, Matrix.of_apply, push_mul_apply, kron_entry]
  rfl

lemma attach_bound (S : Type) [Fintype S] [DecidableEq S]
    (h : Op (√(Fintype.card U : ℝ) • tilt B) T) :
    Op (√(Fintype.card U : ℝ) • tilt (attach B S)) T := by
  rw [attach_tilt, ← Matrix.smul_mul, ← Matrix.smul_kronecker]
  simpa only [mul_one] using (h.kron (Op.one S)).on_right
    (Op.push (Equiv.prodAssoc U E S).symm.injective)

lemma attach_apply [DecidableEq S] (B : Matrix (U × V) E ℝ) (v : E → ℝ) (s : S → ℝ)
    (i : U × V × S) :
    (attach B S *ᵥ prodVec v s) i = (B *ᵥ v) (i.1,i.2.1) * s i.2.2 := by
  rw [attach, ← mulVec_mulVec, push_apply, kron_prodVec, one_mulVec]
  rfl

lemma after_op [DecidableEq U] {A : Matrix Y V ℝ} (ha : Op A L) (hb : Op B T) :
    Op (after A B) (L*T) := by
  simpa only [after, one_mul] using ((Op.one U).kron ha).comp hb

omit [Fintype Y] [Fintype E] in
lemma after_tilt [DecidableEq U] (A : Matrix Y V ℝ) (B : Matrix (U × V) E ℝ) :
    tilt (after A B) = A * tilt B := by
  ext i j
  simp [after,tilt,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

lemma after_bound [DecidableEq U] {A : Matrix Y V ℝ} (ha : Op A L)
    (hb : Op (√(Fintype.card U : ℝ) • tilt B) T) :
    Op (√(Fintype.card U : ℝ) • tilt (after A B)) (L*T) := by
  rw [after_tilt, ← Matrix.mul_smul]
  exact ha.comp hb

omit [Fintype Y] in
lemma after_apply [DecidableEq U] (A : Matrix Y V ℝ) (B : Matrix (U × V) E ℝ)
    (v : E → ℝ) (i : U × Y) :
    (after A B *ᵥ v) i = ∑ j, A i.2 j * (B *ᵥ v) (i.1,j) := by
  rw [after, ← mulVec_mulVec]
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

omit [Fintype Y] in
lemma rotation_observe [DecidableEq S] [DecidableEq U] (s : Signal μ S)
    (v : X → E → ℝ) (B : Matrix (U × V) E ℝ) (A : Matrix (Y × S) (V × S) ℝ) :
    rotation A s.v (fun x => B *ᵥ v x) =
      observe (after A (attach B S)) s (fun x => prodVec (v x) (s.v x)) := by
  ext x i
  rcases i with ⟨u,y⟩
  simp only [rotation, observe, coherent, contract, regroup_act, after_apply,
    Fintype.sum_prod_type, attach_apply, mul_assoc]

end LogRank.TangentQuantum
