module

public import LogRank.ScaleAlgebra.Realign
public import LogRank.PowersEntropy.Tensor.Reindex

/-!
# Changing the indices of operators and quadratic forms
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L M N U : Type}

def via (e : K ≃ I) (f : L ≃ J) (X : Matrix I J ℝ) : Matrix K L ℝ :=
  X.submatrix e f

def pull (e : K ≃ I) (X : Mat I) : Mat K := via e e X

lemma via_apply (e : K ≃ I) (f : L ≃ J) (X : Matrix I J ℝ) (i : K) (j : L) :
    via e f X i j = X (e i) (f j) := rfl

lemma pull_apply (e : K ≃ I) (X : Mat I) (i j : K) :
    pull e X i j = X (e i) (e j) := rfl

lemma via_comp (e : K ≃ I) (f : L ≃ J) (g : M ≃ K) (h : N ≃ L) (X : Matrix I J ℝ) :
    via g h (via e f X) = via (g.trans e) (h.trans f) X := rfl

lemma pull_comp (e : K ≃ I) (g : M ≃ K) (X : Mat I) :
    pull g (pull e X) = pull (g.trans e) X := rfl

@[simp] lemma via_cancel (e : K ≃ I) (f : L ≃ J) (X : Matrix I J ℝ) :
    via e.symm f.symm (via e f X) = X := by ext; simp [via_apply]

@[simp] lemma via_cancel' (e : K ≃ I) (f : L ≃ J) (X : Matrix K L ℝ) :
    via e f (via e.symm f.symm X) = X := by ext; simp [via_apply]

@[simp] lemma pull_cancel (e : K ≃ I) (X : Mat I) : pull e.symm (pull e X) = X :=
  via_cancel e e X

@[simp] lemma pull_cancel' (e : K ≃ I) (X : Mat K) : pull e (pull e.symm X) = X :=
  via_cancel' e e X

lemma pull_injective (e : K ≃ I) : Function.Injective (pull e) :=
  Function.LeftInverse.injective (pull_cancel e)

lemma via_injective (e : K ≃ I) (f : L ≃ J) : Function.Injective (via e f) :=
  Function.LeftInverse.injective (via_cancel e f)

lemma pull_tr (e : K ≃ I) (X : Mat I) : (pull e X)ᵀ = pull e Xᵀ := rfl

lemma pull_one [DecidableEq I] [DecidableEq K] (e : K ≃ I) :
    pull e (1 : Mat I) = 1 := Matrix.submatrix_one_equiv e

lemma pull_smul (e : K ≃ I) (a : ℝ) (X : Mat I) :
    pull e (a • X) = a • pull e X := rfl

lemma via_smul (e : K ≃ I) (f : L ≃ J) (a : ℝ) (X : Matrix I J ℝ) :
    via e f (a • X) = a • via e f X := rfl

lemma pull_sum (e : K ≃ I) (s : Finset U) (X : U → Mat I) :
    pull e (∑ i ∈ s, X i) = ∑ i ∈ s, pull e (X i) := by
  ext
  simp only [pull_apply,Matrix.sum_apply]

lemma pull_prod (e : K ≃ I) (f : L ≃ J) (X : Mat I) (Y : Mat J) :
    pull (e.prodCongr f) (X ⊗ₖ Y) = pull e X ⊗ₖ pull f Y := rfl

lemma via_prod {I' J' : Type} (e : K ≃ I) (f : L ≃ J) (g : M ≃ I') (h : N ≃ J')
    (X : Matrix I I' ℝ) (Y : Matrix J J' ℝ) :
    via (e.prodCongr f) (g.prodCongr h) (X ⊗ₖ Y) = via e g X ⊗ₖ via f h Y := rfl

lemma kron_sum_right (s : Finset U) (X : Mat I) (Y : U → Mat J) :
    X ⊗ₖ (∑ i ∈ s, Y i) = ∑ i ∈ s, X ⊗ₖ Y i := by
  ext
  simp only [kron_entry,Matrix.sum_apply,Finset.mul_sum]

lemma kron_sum_left (s : Finset U) (X : U → Mat I) (Y : Mat J) :
    (∑ i ∈ s, X i) ⊗ₖ Y = ∑ i ∈ s, X i ⊗ₖ Y := by
  ext
  simp only [kron_entry,Matrix.sum_apply,Finset.sum_mul]

lemma pull_psd (e : K ≃ I) {X : Mat I} (hx : X.PosSemidef) : (pull e X).PosSemidef :=
  hx.submatrix _

lemma pull_pd (e : K ≃ I) {X : Mat I} (hx : X.PosDef) : (pull e X).PosDef :=
  hx.submatrix e.injective

variable [Fintype I] [Fintype K]

lemma pull_mul (e : K ≃ I) (X Y : Mat I) :
    pull e (X * Y) = pull e X * pull e Y := (Matrix.submatrix_mul_equiv X Y e e e).symm

lemma pull_inv [DecidableEq I] [DecidableEq K] (e : K ≃ I) (X : Mat I) :
    pull e X⁻¹ = (pull e X)⁻¹ := (Matrix.inv_submatrix_equiv X e e).symm

lemma trace_pull (e : K ≃ I) (X : Mat I) : (pull e X).trace = X.trace :=
  PowersEntropy.trace_submatrix _ _

lemma dom_pull (e : K ≃ I) {X Y : Mat I} (h : Dom X Y) : Dom (pull e X) (pull e Y) := by
  intro v
  unfold pull via
  rw [quad_submatrix,quad_submatrix]
  exact h _

lemma pull_dom (e : K ≃ I) {X Y : Mat I} (h : Dom (pull e X) (pull e Y)) : Dom X Y := by
  simpa only [pull_cancel] using dom_pull e.symm h

lemma ptr_pull (e : K ≃ I) (f : L ≃ J) (X : Mat (I × J)) :
    ptr (pull (e.prodCongr f) X) = pull f (ptr X) := by
  ext i j
  exact e.sum_comp (fun k => X (k,f i) (k,f j))

variable [Fintype J] [Fintype L]

lemma via_act (e : K ≃ I) (f : L ≃ J) (P : Mat I) (Q : Mat J) (X : Matrix I J ℝ) :
    via e f (act P Q X) = act (pull e P) (pull f Q) (via e f X) := by
  simp only [pull,via,act,transpose_submatrix,Matrix.submatrix_mul_equiv]

lemma ip_via (e : K ≃ I) (f : L ≃ J) (X Y : Matrix I J ℝ) :
    ip (via e f X) (via e f Y) = ip X Y := by
  rw [via,via,ip,ip,transpose_submatrix,Matrix.submatrix_mul_equiv,
    PowersEntropy.trace_submatrix]

lemma energy_via (e : K ≃ I) (f : L ≃ J) (P : Mat I) (Q : Mat J) (X : Matrix I J ℝ) :
    energy (via e f X) (pull e P) (pull f Q) = energy X P Q := by
  rw [energy,← via_act,ip_via,energy]

lemma energy_pull (e : K ≃ I) (f : L ≃ J) (P : Mat K) (Q : Mat L) (X : Matrix I J ℝ) :
    energy (via e f X) P Q = energy X (pull e.symm P) (pull f.symm Q) := by
  rw [← energy_via e f,pull_cancel',pull_cancel']

lemma fnorm_via (e : K ≃ I) (f : L ≃ J) (X : Matrix I J ℝ) :
    fnorm (via e f X) = fnorm X := by
  simp only [fnorm,← ip_self,ip_via]

end LogRank.ScaleAlgebra
