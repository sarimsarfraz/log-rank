module
public import LogRank.TangentSpan.Advance
public import LogRank.TangentPoint.Spec

/-! Vector coordinates of marked coefficient fields. -/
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

def pack (Y : Matrix (U × I) V ℝ) (i : U × I × V) := Y (i.1,i.2.1) i.2.2

def unroll (v : U × I × V → ℝ) : Matrix (U × I) V ℝ :=
  Matrix.of fun i j => v (i.1,i.2,j)

omit [Fintype U] [Fintype I] [Fintype V] in
lemma pack_unroll (v : U × I × V → ℝ) : pack (unroll v) = v := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma unroll_pack (Y : Matrix (U × I) V ℝ) : unroll (pack Y) = Y := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma pack_sub (Y Z : Matrix (U × I) V ℝ) : pack (Y-Z) = pack Y - pack Z := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma pack_scale (a : ℝ) (Y : Matrix (U × I) V ℝ) : pack (a • Y) = a • pack Y := rfl

lemma associate (v : U × I × V → ℝ) :
    push (Equiv.prodAssoc U I V).symm *ᵥ v = coords (unroll v) := by
  funext i
  rw [push_apply]
  rfl

lemma packed_dot (Y Z : Matrix (U × I) V ℝ) : pack Y ⬝ᵥ pack Z = ip Y Z := by
  have he := push_mulVec_dot (Equiv.prodAssoc U I V).symm.injective (pack Y) (pack Z)
  rwa [associate,associate,coords_dot,unroll_pack,unroll_pack,eq_comm] at he

lemma packed_norm (Y : Matrix (U × I) V ℝ) : vnorm (pack Y) = fnorm Y := by
  rw [vnorm,packed_dot,ip_self,fnorm]

lemma unroll_norm (v : U × I × V → ℝ) : fnorm (unroll v) = vnorm v := (packed_norm _).symm

omit [Fintype U] [Fintype I] [Fintype V] in
lemma at_mark (Y : Matrix (U × I) V ℝ) (u : U) :
    (fun i => pack Y (u,i)) = coords (face Y u) := rfl

lemma width_unroll {y : X → U × I × V → ℝ} (h : Width μ y r) :
    Width μ (fun x => coords (unroll (y x))) r := by
  apply (h.map (push (Equiv.prodAssoc U I V).symm)).congr
  intro x _
  exact (associate _).symm

lemma norm_fibres (v : U × V → ℝ) :
    vnorm v ^ 2 = ∑ u, vnorm (fun i => v (u,i)) ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_prod_type]

lemma norm_marks (Y : Matrix (U × I) V ℝ) :
    fnorm Y ^ 2 = ∑ u, fnorm (face Y u) ^ 2 := by
  rw [← packed_norm,norm_fibres]
  exact sum_congr rfl fun u _ => by rw [at_mark,coords_norm]

end LogRank.TangentArray
