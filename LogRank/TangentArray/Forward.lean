module
public import LogRank.TangentArray.Mark

/-! Tangent action in physical matrix coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

def forward (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (x : X) :=
  unroll (action A (fun t => coords (F t)) x)

omit [Fintype U] [Fintype I] [Fintype V] in
lemma forward_apply (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (x : X)
    (u : U) (i : I) (v : V) :
    forward A F x (u,i) v = ∑ t, A (x,u) t * F t i v := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma forward_pack (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (x : X) :
    pack (forward A F x) = action A (fun t => coords (F t)) x := rfl

omit [Fintype U] [Fintype I] [Fintype J] in
lemma forward_right (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (C : Matrix V J ℝ) (x : X) :
    forward A (fun t => F t * C) x = forward A F x * C := by
  ext ⟨u,i⟩ j
  simp only [forward_apply,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

omit [Fintype J] [Fintype V] in
lemma forward_left (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (C : Matrix J I ℝ) (x : X) :
    forward A (fun t => C * F t) x = onMark U C * forward A F x := by
  ext ⟨u,j⟩ v
  change (∑ t, A (x,u) t * (C * F t) j v) = (onMark U C *ᵥ (forward A F x).col v) (u,j)
  rw [mark_apply]
  simp only [Matrix.mul_apply,mul_sum,mulVec_apply,dotProduct,row_apply,col_apply,forward_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype U] [Fintype V] [Fintype I] in
lemma Supported.forward_eq (h : Supported μ A) {F G : X → Matrix I V ℝ}
    (he : ∀ t, 0 < μ t → F t = G t) (x : X) : forward A F x = forward A G x := by
  have hg : action A (fun t => coords (F t)) = action A (fun t => coords (G t)) :=
    h.congr fun t ht => congrArg coords (he t ht)
  rw [forward,forward,hg]

omit [Fintype V] in
lemma forward_grade (A : Matrix (X × U) X ℝ) (F : X → Matrix (Mono W n) V ℝ)
    (x : X) (j : ℕ) :
    forward A (fun t => grade j (F t)) x = part j (forward A F x) := by
  ext ⟨u,w⟩ v
  by_cases h : w.deg = j <;>
    simp [forward_apply,part,TangentFock.grade,TangentFock.slice_entry,h]

omit [Fintype U] [Fintype V] [Fintype I] in
lemma Supported.forward_zero (h : Supported μ A) {F : X → Matrix I V ℝ}
    (he : ∀ t, 0 < μ t → F t = 0) (x : X) : forward A F x = 0 := by
  rw [h.forward_eq (G := fun _ => 0) he x]
  ext ⟨u,i⟩ j
  simp [forward_apply]

end LogRank.TangentArray
