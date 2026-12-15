module
public import LogRank.TangentFock.Product
public import LogRank.TangentSeed.Coords

/-! The physical projection after multiplication is a bounded map on the tensor square. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open TangentAlgebra TangentSeed
open TangentResidual (multiplication_op productBound_pos)

theorem product_op (W : Type) [Fintype W] (n : ℕ) :
    Op (product W n n) (productBound n) := by
  have h := (Op.of_small (basis_small W (n+n)).transpose).on_left
    ((multiplication_op W n).on_right (Op.of_small (small_kron (basis_small W n) (basis_small W n))))
  rwa [intertwine,← Matrix.mul_assoc,basis_gram,Matrix.one_mul] at h

def sqCoeffs (X : Matrix (Mono W n) V ℝ) : Matrix (Mono W (n+n)) (V × V) ℝ :=
  product W n n * (X ⊗ₖ X)

omit [Fintype V] in
lemma square_basis (X : Matrix (Mono W n) V ℝ) :
    square (basis W n * X) = basis W (n+n) * sqCoeffs X := by
  rw [square,mul_kronecker_mul,← Matrix.mul_assoc,intertwine,Matrix.mul_assoc,sqCoeffs]

def bad (P : Mat (V × V)) (X : Matrix (Mono W n) V ℝ) := sqCoeffs X * P

/-- Rearrange the two row axes before multiplying and projecting. -/
def regroup (W V : Type) [Fintype W] (n : ℕ) :
    ((Mono W n × V) × (Mono W n × V)) ≃ ((Mono W n × Mono W n) × (V × V)) :=
  ⟨fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)),fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)),
    fun _ => rfl,fun _ => rfl⟩

def mix (W : Type) [Fintype W] (n : ℕ) (P : Mat (V × V)) :
    Matrix (Mono W (n+n) × (V × V)) ((Mono W n × V) × (Mono W n × V)) ℝ :=
  (product W n n ⊗ₖ Pᵀ) * push (regroup W V n)

theorem mix_op (W : Type) [Fintype W] (n : ℕ) {P : Mat (V × V)} (hp : Small P) :
    Op (mix W n P) (productBound n) := by
  simpa only [mix,mul_one] using ((product_op W n).kron (Op.of_small hp.transpose)).on_right
    (Op.push (regroup W V n).injective)

lemma mix_entry (P : Mat (V × V)) (x y : Mono W n) (v w : V)
    (z : Mono W (n+n)) (i : V × V) :
    mix W n P (z,i) ((x,v),(y,w)) = product W n n z (x,y) * P (v,w) i := by
  rw [mix,mul_push_apply]
  rfl

theorem mix_apply (P : Mat (V × V)) (X Y : Matrix (Mono W n) V ℝ) :
    mix W n P *ᵥ prodVec (coords X) (coords Y) = coords (product W n n * (X ⊗ₖ Y) * P) := by
  have he : push (regroup W V n) *ᵥ prodVec (coords X) (coords Y) = coords (X ⊗ₖ Y) := by
    funext i
    rw [push_apply]
    rfl
  rw [mix,← mulVec_mulVec,he,coords_mul,transpose_transpose]

end LogRank.TangentFock
