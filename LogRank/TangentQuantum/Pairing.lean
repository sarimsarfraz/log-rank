module
public import LogRank.TangentQuantum.Weighted

/-! Compressed test pairing, including a test multiplied in one tensor register. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def readout (v : U → ℝ) (d : ℝ) (w : U × Z → ℝ) (i : Z) :=
  ∑ j, √d * v j * w (j,i)

lemma incoming_eq (u : Signal μ U) (d : ℝ) (w : X → U × Z → ℝ) (g : X → Z → ℝ)
    (z x y : X) :
    incoming u d w g z x y = readout (u.v z) d (w x) ⬝ᵥ g y := by
  simp only [incoming,readout,dotProduct,Finset.sum_mul]
  exact sum_comm

omit [Fintype Z] in
lemma readout_eq (u : Signal μ U) (A : Matrix (U × Z) E ℝ) (d : ℝ) (z : X) (w : E → ℝ) :
    readout (u.v z) d (A *ᵥ w) = pencil u A d z *ᵥ w := by
  rw [pencil_apply,← column_apply]
  ext i
  simp only [readout,mulVec,columnTest,of_apply,dotProduct]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype Y] in
lemma readout_lift (u : Signal μ U) (D : Matrix Y (P × Z) ℝ) (d : ℝ)
    (z x : X) (a : X → P → ℝ) (w : X → U × Z → ℝ) :
    readout (u.v z) d (liftField D (fun t i => a t i.2.1 * w t (i.1,i.2.2)) x) =
      D *ᵥ prodVec (a x) (readout (u.v z) d (w x)) := by
  ext i
  simp only [readout,liftField,mulVec,dotProduct,prodVec,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def timesTest (D : Matrix Y (P × Z) ℝ) (F : X → Matrix Z E ℝ) (z : X) : Matrix Y (P × E) ℝ :=
  D * ((1 : Mat P) ⊗ₖ F z)

omit [Fintype X] [Fintype Y] in
lemma timesTest_apply (D : Matrix Y (P × Z) ℝ) (F : X → Matrix Z E ℝ) (z : X)
    (a : P → ℝ) (w : E → ℝ) :
    timesTest D F z *ᵥ prodVec a w = D *ᵥ prodVec a (F z *ᵥ w) := by
  rw [timesTest,← mulVec_mulVec,kron_prodVec,one_mulVec]

omit [Fintype X] in
lemma timesTest_op {D : Matrix Y (P × Z) ℝ} {F : X → Matrix Z E ℝ} {z : X} {L R : ℝ}
    (hD : Op D L) (hf : Op (F z) R) : Op (timesTest D F z) (L*R) := by
  simpa only [timesTest,one_mul] using hD.comp ((Op.one P).kron hf)

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)


lemma Bands.compressed_pairing (u : Signal μ U) (A : Matrix (U × Z) E ℝ)
    (w : X → E → ℝ) (g : X → Z → ℝ) :
    μ.E (fun x => (A *ᵥ w x) ⬝ᵥ TangentQuantum.action (B.operator u) g x) =
      1000 * B.weighted (pencil u A d) w g := by
  rw [B.action_integral]
  simp only [incoming_eq,readout_eq,weighted]

lemma Bands.product_pairing (u : Signal μ U) (A : Matrix (U × Z) E ℝ)
    (w : X → E → ℝ) (D : Matrix Y (P × Z) ℝ) (a : X → P → ℝ) (g : X → Y → ℝ) :
    μ.E (fun x => liftField D (fun t i => a t i.2.1 * (A *ᵥ w t) (i.1,i.2.2)) x ⬝ᵥ
      TangentQuantum.action (B.operator u) g x) =
      1000 * B.weighted (timesTest D (pencil u A d)) (fun x => prodVec (a x) (w x)) g := by
  rw [B.action_integral]
  simp only [incoming_eq,readout_lift,readout_eq,weighted,timesTest_apply]

end LogRank.TangentQuantum
