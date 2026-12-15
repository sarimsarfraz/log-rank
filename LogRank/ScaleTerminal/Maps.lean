module
public import LogRank.ScaleTerminal.Numeric

/-! Fixing the last vector in a tensor map and projecting to an original component. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {X U V Z : Type} [Fintype U] [Fintype V] [Fintype Z]
  {A : Matrix Z (U × V) ℝ} {B : ℝ}

def lastMap (A : Matrix Z (U × V) ℝ) (v : V → ℝ) : Matrix Z U ℝ :=
  slice (A * push (Equiv.prodComm V U)) v

omit [Fintype Z] in
lemma lastMap_apply (A : Matrix Z (U × V) ℝ) (v : V → ℝ) (u : U → ℝ) :
    lastMap A v *ᵥ u = A *ᵥ prodVec u v := by
  rw [lastMap,slice_apply,← mulVec_mulVec]
  congr 1
  funext z
  rw [push_apply]
  exact mul_comm _ _

omit [Fintype Z] in
lemma lastMap_add (A : Matrix Z (U × V) ℝ) (v w : V → ℝ) :
    lastMap A (v+w) = lastMap A v + lastMap A w := slice_add _ _ _

omit [Fintype Z] in
lemma lastMap_smul (A : Matrix Z (U × V) ℝ) (r : ℝ) (v : V → ℝ) :
    lastMap A (r • v) = r • lastMap A v := slice_smul _ _ _

lemma lastMap_op (hA : Op A B) {v : V → ℝ} (hv : vnorm v ≤ 1) :
    Op (lastMap A v) B :=
  ((hA.on_right (Op.push (Equiv.prodComm V U).injective)).slice v).mono
    (mul_le_of_le_one_right hA.nn hv)

def component {F : Collection X} (i : F.L) : Matrix (F.U i) F.Z ℝ :=
  (push (Sigma.mk i : F.U i → F.Z))ᵀ

lemma component_apply {F : Collection X} (i : F.L) (v : F.Z → ℝ) (z : F.U i) :
    (component (F := F) i *ᵥ v) z = v ⟨i,z⟩ :=
  push_tr_apply _ _ _

lemma component_op {F : Collection X} (i : F.L) : Op (component (F := F) i) 1 := by
  refine (Op.push ?_).transpose
  exact fun _ _ h => Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq

lemma kept {F : Collection X} (i : F.L) {k : ℕ} (h : F.level i ≤ k)
    (B : ℝ) (x : X) :
    component (F := F) i *ᵥ F.retained k B x = B⁻¹ • F.u i x := by
  funext z
  rw [component_apply]
  simp [Collection.retained,joinVec,h]

lemma dropped {F : Collection X} (i : F.L) {k : ℕ} (h : k < F.level i)
    (B : ℝ) (x : X) :
    component (F := F) i *ᵥ F.retained k B x = 0 := by
  funext z
  rw [component_apply]
  simp [Collection.retained,joinVec,not_le.mpr h]

end LogRank.ScaleTerminal
