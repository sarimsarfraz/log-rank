module
public import LogRank.TangentArray.Pack

/-! Commuting a tangent with fixed linear maps on the preceding support. -/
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

def onMark (U : Type) (M : Matrix W V ℝ) := (1 : Mat U) ⊗ₖ M

omit [Fintype W] in
lemma mark_apply (M : Matrix W V ℝ) (v : U × V → ℝ) (u : U) (w : W) :
    (onMark U M *ᵥ v) (u,w) = (M *ᵥ (fun i => v (u,i))) w := by
  simp [onMark,mulVec_apply,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

omit [Fintype W] in
lemma mark_row (M : Matrix W V ℝ) (v : U × V → ℝ) (u : U) :
    (fun w => (onMark U M *ᵥ v) (u,w)) = M *ᵥ (fun i => v (u,i)) :=
  funext (mark_apply _ _ _)

lemma mark_op (U : Type) [Fintype U] {M : Matrix W V ℝ} (h : Op M r) : Op (onMark U M) r := by
  simpa only [onMark,one_mul] using (Op.one U).kron h

lemma mark_small (U : Type) [Fintype U] {M : Matrix W V ℝ} (h : Small M) :
    Small (onMark U M) := (mark_op U (Op.of_small h)).small

lemma mark_dot {M : Matrix W V ℝ} (h : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v) (x y : U × V → ℝ) :
    (onMark U M *ᵥ x) ⬝ᵥ (onMark U M *ᵥ y) = x ⬝ᵥ y := by
  rw [mv_dot]
  congr 1
  funext ⟨u,i⟩
  rw [show (onMark U M)ᵀ = onMark U Mᵀ by rw [onMark,onMark,kron_trans,transpose_one],
    mark_apply,mark_row,h]

lemma mark_norm {M : Matrix W V ℝ} (h : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v) (x : U × V → ℝ) :
    vnorm (onMark U M *ᵥ x) = vnorm x := by rw [vnorm,mark_dot h,vnorm]

/-- A tangent on a restriction must vanish outside the earlier support in its input index. -/
def Supported (μ : Law X) (A : Matrix (X × U) X ℝ) : Prop :=
  ∀ x i t, μ t = 0 → A (x,i) t = 0

omit [Fintype U] [Fintype V] in
lemma Supported.congr (h : Supported μ A) {g : X → V → ℝ}
    (e : ∀ t, 0 < μ t → f t = g t) : action A f = action A g := by
  funext x i
  apply sum_congr rfl
  intro t _
  rcases (μ.nn t).eq_or_lt with ht|ht
  · rw [h x i.1 t ht.symm,zero_mul,zero_mul]
  rw [e t ht]

omit [Fintype W] in
lemma act_map (A : Matrix (X × U) X ℝ) (M : Matrix W V ℝ) (f : X → V → ℝ) (x : X) :
    action A (fun t => M *ᵥ f t) x = onMark U M *ᵥ action A f x := by
  funext ⟨u,w⟩
  rw [mark_apply]
  simp only [action,mulVec_apply,dotProduct,row_apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype U] [Fintype V] in
lemma act_scale (A : Matrix (X × U) X ℝ) (a : ℝ) (f : X → V → ℝ) (x : X) :
    action A (fun t => a • f t) x = a • action A f x := by
  funext i
  simp only [action,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype W] in
lemma Supported.image (h : Supported μ A) {M : Matrix W V ℝ}
    (he : ∀ t, 0 < μ t → g t = r • (M *ᵥ f t)) (x : X) :
    action A g x = r • (onMark U M *ᵥ action A f x) := by
  rw [h.congr he,act_scale,act_map]

end LogRank.TangentArray
