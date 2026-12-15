module
public import LogRank.TangentSeed.Physical
public import LogRank.ScaleModel.Observable

/-! Vector coordinates of physical matrices and linear changes of the two axes. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {U V W J X : Type}

/-- Row index first, physical index second. -/
def coords (B : Matrix U V ℝ) (i : U × V) := B i.1 i.2

lemma as_coords (B : Matrix U V ℝ) : asMat (coords B) = B := rfl

lemma coords_as (v : U × V → ℝ) : coords (asMat v) = v := rfl

lemma coords_scale (r : ℝ) (B : Matrix U V ℝ) : coords (r • B) = r • coords B := rfl

lemma coords_sub (B C : Matrix U V ℝ) : coords (B-C) = coords B - coords C := rfl

variable [Fintype U] [Fintype V] [Fintype W] [Fintype J] [Fintype X]

lemma coords_dot (B C : Matrix U V ℝ) : coords B ⬝ᵥ coords C = ip B C := by
  rw [ip_sum,dotProduct,Fintype.sum_prod_type]
  rfl

lemma coords_norm (B : Matrix U V ℝ) : vnorm (coords B) = fnorm B := by
  rw [vnorm,coords_dot,ip_self,fnorm]

omit [Fintype U] [Fintype V] in
lemma coords_center (μ : Law X) (Y : X → Matrix U V ℝ) (x : X) :
    coords (center μ Y x) = coords (Y x) - mean μ (fun i => coords (Y i)) := by
  funext i
  simp only [coords,center,matMean_apply,Matrix.sub_apply,Pi.sub_apply,
    mean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Law.E]

omit [Fintype J] [Fintype W] in
lemma coords_mul (A : Matrix J U ℝ) (B : Matrix W V ℝ) (Y : Matrix U V ℝ) :
    (A ⊗ₖ B) *ᵥ coords Y = coords (A * Y * Bᵀ) := by
  exact congrArg coords (asMat_mul A B (coords Y))

omit [Fintype W] in
lemma coords_right [DecidableEq U] (Y : Matrix U V ℝ) (B : Matrix V W ℝ) :
    ((1 : Mat U) ⊗ₖ Bᵀ) *ᵥ coords Y = coords (Y * B) := by
  rw [coords_mul,transpose_transpose,Matrix.one_mul]

lemma observe_right {Y : X → Matrix U V ℝ} {g : X → J → ℝ} {μ : Law X} {a b : ℝ}
    (h : Observable μ g a (fun x => coords (Y x))) {B : Matrix V W ℝ} (hb : Op B b) :
    Observable μ g (b*a) (fun x => coords (Y x * B)) := by
  obtain ⟨A,ha,he⟩ := h
  have ht : Op ((1 : Mat U) ⊗ₖ Bᵀ) b := by simpa using (Op.one U).kron hb.transpose
  refine ⟨_,ht.comp ha,fun x hx => ?_⟩
  rw [← mulVec_mulVec,he x hx,coords_right]

theorem stable_of_scalar {Y : X → Matrix U V ℝ} {g : X → J → ℝ}
    {μ ν : Law X} {a K r c ε : ℝ}
    (h : Observable μ g a (fun x => coords (Y x))) (ha : 0 < a)
    (hg : Scalar μ K r g) (hb : Bdd μ g 1)
    (hK : 2 ≤ K) (hc : 0 < c) (hc' : c ≤ r) (hs : 192/c ≤ log K)
    (hn : Shift μ ν (K^(r-c))) (he : a*a * (2*K^(-c/3)) ≤ ε^2) :
    Stable μ ν Y ε := by
  intro B hB
  have hi := observe_right h (Op.of_small hB)
  rw [one_mul] at hi
  have hu := (hi.stable hi hg hb hK hc hc' hs hn (Op.one (U × V)) ha).trans he
  simp only [Matrix.one_mulVec,coords_dot,ip_self,← fnorm_sq] at hu
  linarith only [(abs_le.mp hu).2]

end LogRank.TangentSeed
