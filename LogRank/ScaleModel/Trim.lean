module
public import LogRank.ScaleModel.Tensor
public import LogRank.ScaleModel.Normalize

/-! Dimension bounds for a partially evaluated pencil, with no cost for the free variables. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open scoped ComplexOrder

variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {a R : ℝ}

lemma Op.frob (A : Matrix Z U ℝ) : Op A (fnorm A) := by
  refine ⟨fnorm_nn _, fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (fnorm_nn _) (vnorm_nn _)), mul_pow, fnorm_sq, vnorm_sq]
  simp only [dot_sq, mulVec_apply, hs2, Finset.sum_mul]
  exact sum_le_sum fun i _ => by simpa only [dot_sq, Matrix.row_apply, Finset.sum_mul] using dot_cs (A.row i) v

omit [Fintype Z] in
lemma slice_entry (A : Matrix Z (U × H) ℝ) (v : U → ℝ) (i : Z) (j : H) :
    slice A v i j = (fun k => A i (k,j)) ⬝ᵥ v := by
  simp [slice, Matrix.mul_apply, Fintype.sum_prod_type, inject, Matrix.one_apply, dotProduct]

omit [Fintype Z] in
lemma slice_add (A : Matrix Z (U × H) ℝ) (v w : U → ℝ) :
    slice A (v+w) = slice A v + slice A w := by
  ext i j
  rw [Matrix.add_apply, slice_entry, slice_entry, slice_entry, dotProduct_add]

omit [Fintype Z] in
lemma slice_smul (A : Matrix Z (U × H) ℝ) (r : ℝ) (v : U → ℝ) :
    slice A (r • v) = r • slice A v := by
  ext i j
  rw [Matrix.smul_apply, slice_entry, slice_entry, dotProduct_smul]

lemma Spread.slice (h : Spread μ u a) (A : Matrix Z (U × H) ℝ) :
    μ.E (fun x => hs2 (ScaleModel.slice A (u x))) ≤ a * hs2 A := by
  simp only [hs2, Fintype.sum_prod_type, slice_entry, Law.E_sum_finset, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (f := fun k j => a * A i (k, j) ^ 2)]
  refine sum_le_sum fun j _ => ?_
  simpa only [dot_sq, Finset.mul_sum, dotProduct_comm] using h (fun k => A i (k,j))

/-- The high spectral residual is measured by the norm of the inserted vector.
For the retained part, the output dimension bounds the Hilbert–Schmidt cost. -/
lemma slice_error {Δ : Mat U} {A : Matrix Z (U × H) ℝ} (hd : Δ.PosSemidef)
    (ha : 0 ≤ a) (he : Dom (second μ u) (a • (1 : Mat U) + Δ)) (hA : Op A R) :
    ∃ f : X → ℝ, (∀ x, Op (slice A (u x)) (f x)) ∧
      μ.E (fun x => f x ^ 2) ≤ 4 * (a*Fintype.card Z + Δ.trace) * R^2 := by
  obtain ⟨P, _, hp, ht⟩ := spectral_trim μ u hd ha he
  let y := fun x => P *ᵥ u x
  refine ⟨fun x => fnorm (slice A (y x)) + R * vnorm (u x - y x), ?_, ?_⟩
  · intro x
    have h := (Op.frob (slice A (y x))).add (hA.slice (u x - y x))
    rwa [← slice_add, add_sub_cancel] at h
  · calc
      _ ≤ μ.E (fun x => 2 * hs2 (slice A (y x)) + (2 * R^2) * vnorm (u x - y x)^2) := by
        refine μ.E_mono fun x _ => ?_
        rw [← fnorm_sq]
        nlinarith [sq_nonneg (fnorm (slice A (y x)) - R * vnorm (u x - y x))]
      _ ≤ _ := by
        rw [Law.E_add, Law.E_mul_left, Law.E_mul_left]
        have ha' := (hp.slice A).trans (mul_le_mul_of_nonneg_left hA.hs_bound
          (show 0 ≤ 2*a by positivity))
        unfold y
        linarith only [ha', mul_le_mul_of_nonneg_left ht (sq_nonneg R)]

end LogRank.ScaleModel
