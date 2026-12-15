module
public import LogRank.ScaleModel.Shifted

/-! Adjoining a scalar coordinate and multiplying by powers of a linear functional. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {U H Z V : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  {p q n : ℕ} {R D : ℝ}

lemma power_dot (v w : U → ℝ) (p : ℕ) :
    power p v ⬝ᵥ power p w = (v ⬝ᵥ w)^p := by
  have h := product_dot (U := fun _ : Fin p => U) (fun _ => v) (fun _ => w)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  exact h

lemma atPower_inject (u v : U → ℝ) (p : ℕ) (H : Type) [Fintype H] [DecidableEq H] :
    atPower (inject (power p u) (1 : Mat H))ᵀ v = (u ⬝ᵥ v)^p • (1 : Mat H) := by
  ext i j
  rw [atPower, slice_entry, ← power_dot]
  simp only [dotProduct, transpose_apply, inject, of_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  by_cases he : i = j <;> simp [he, Ne.symm]

lemma Rep.scalar {u : U → ℝ} (hu : vnorm u ≤ D)
    (p : ℕ) (H : Type) [Fintype H] [DecidableEq H] :
    Rep p (fun v => (u ⬝ᵥ v)^p • (1 : Mat H)) (D^p) := by
  refine ⟨_, (Op.inject (power p u) H).transpose.mono ?_, fun v => atPower_inject u v p H⟩
  rw [power_norm]
  exact pow_le_pow_left₀ (vnorm_nn _) hu _

lemma Rep.scalePower {f : (U → ℝ) → Matrix Z H ℝ} {u : U → ℝ} (h : Rep p f R)
    (hu : vnorm u ≤ D) (eq : q+p=n) :
    Rep n (fun v => (u ⬝ᵥ v)^q • f v) (D^q*R) := by
  apply ((Rep.scalar hu q Z).mul h eq).congr
  intro v
  rw [Matrix.smul_mul, Matrix.one_mul]

omit [Fintype U] in
lemma outer_apply (v : U → ℝ) (w x : V → ℝ) :
    vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  rw [vecMulVec_mulVec]
  ext i
  simp [mul_comm]

lemma Op.outer {v : U → ℝ} {w : V → ℝ} (hv : vnorm v ≤ R) (hw : vnorm w ≤ D) :
    Op (vecMulVec v w) (R*D) := by
  have hr := (vnorm_nn _).trans hv
  have hd := (vnorm_nn _).trans hw
  refine ⟨mul_nonneg hr hd, fun x => ?_⟩
  rw [outer_apply, vnorm_scale, mul_comm, mul_assoc]
  apply mul_le_mul hv _ (abs_nonneg _) hr
  exact (dot_bound w x).trans (mul_le_mul_of_nonneg_right hw (vnorm_nn _))

/-- Add a scalar coordinate. Both coordinate maps include the inverse normalization. -/
def padVec (u : U → ℝ) : Option U → ℝ
  | none => 1/2
  | some i => u i / 2

def scalarCoord (U : Type) : Option U → ℝ
  | none => 2
  | some _ => 0

def tailCoord (U : Type) : Matrix U (Option U) ℝ := (2:ℝ) • (push some)ᵀ

lemma padVec_unit {u : U → ℝ} (h : vnorm u ≤ 1) : vnorm (padVec u) ≤ 1 := by
  have he : padVec u ⬝ᵥ padVec u = 1/4 + (u ⬝ᵥ u)/4 := by
    rw [dot_sq, Fintype.sum_option, dot_sq, Finset.sum_div]
    simp [padVec, div_pow]
    norm_num
  rw [vnorm_iff zero_le_one, he]
  linarith only [(vnorm_iff zero_le_one).mp h]

lemma tailCoord_apply (u : U → ℝ) : tailCoord U *ᵥ padVec u = u := by
  funext i
  rw [tailCoord, smul_mulVec, Pi.smul_apply, push_tr_apply, padVec, smul_eq_mul]
  ring

lemma tailCoord_op (U : Type) [Fintype U] : Op (tailCoord U) 2 := by
  simpa only [mul_one, tailCoord] using
    (Op.push (f := some) (@Option.some_injective U)).transpose.scale (show (0:ℝ) ≤ 2 by norm_num)

lemma scalarCoord_apply (u : U → ℝ) : scalarCoord U ⬝ᵥ padVec u = 1 := by
  simp [scalarCoord, padVec, dotProduct, Fintype.sum_option]

lemma scalarCoord_norm (U : Type) [Fintype U] : vnorm (scalarCoord U) ≤ 2 := by
  rw [vnorm_iff (by norm_num)]
  simp [scalarCoord, dotProduct, Fintype.sum_option]
  norm_num

def direction (C : Matrix U V ℝ) (ℓ : V → ℝ) (u : U → ℝ) := C - vecMulVec u ℓ

omit [Fintype U] in
lemma direction_apply (C : Matrix U V ℝ) (ℓ : V → ℝ) (u : U → ℝ) (v : V → ℝ) :
    direction C ℓ u *ᵥ v = C *ᵥ v - (ℓ ⬝ᵥ v) • u := by
  rw [direction, sub_mulVec, outer_apply]

lemma direction_op {C : Matrix U V ℝ} {ℓ : V → ℝ} {u : U → ℝ}
    (hC : Op C 2) (hl : vnorm ℓ ≤ 2) (hu : vnorm u ≤ 1) :
    Op (direction C ℓ u) 4 := by
  exact (hC.sub (Op.outer hu hl)).mono (by norm_num)

end LogRank.ScaleModel
