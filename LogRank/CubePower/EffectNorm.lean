module
public import LogRank.CubePower.Signals

/-! Norm estimates for contractions and projections. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}


lemma of_dom_one {F : Mat ι} (hf : F.PosSemidef) (h : Dom F 1) : Contractive F :=
  ⟨hf,h.psd (symm_of_psd hf) transpose_one⟩

lemma compress_effect {F : Mat ι} (h : Contractive F)
    {T : Matrix ι κ ℝ} (ht : Small T) : Contractive (Tᵀ * F * T) := by
  refine of_dom_one (psd_compress h.1 _) fun v => ?_
  rw [quad_compress,quad_one]
  exact (h.le _).trans (ht _)

lemma fixRight_effect {F : Mat (ι × κ)} (h : Contractive F)
    {v : κ → ℝ} (hv : v ⬝ᵥ v ≤ 1) : Contractive (fixRight F v) := by
  refine compress_effect h (fun x => ?_)
  rw [appendVec_mul,pair_dot]
  exact mul_le_of_le_one_right (dot_nn _) hv

lemma fixLeft_effect {F : Mat (ι × κ)} (h : Contractive F)
    {v : ι → ℝ} (hv : v ⬝ᵥ v ≤ 1) : Contractive (fixLeft F v) :=
  fixRight_effect (h.reindex (Equiv.prodComm _ _)) hv

lemma effect_sq {F : Mat ι} (h : Contractive F) : Dom (Fᵀ * F) F := by
  let R := root h.1
  have hr : Rᵀ * F * R = Fᵀ * F := by
    rw [show Rᵀ = R from root_symm _,symm_of_psd h.1]
    calc
      R * F * R = R * (R * R) * R := by rw [show R * R = F from root_mul _]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc (R * R),
        show R * R = F from root_mul _]
  have hv := (Dom.of_psd h.2).compress R
  rwa [hr,Matrix.mul_one,show Rᵀ * R = F from root_gram _] at hv

lemma effect_norm {F : Mat ι} (h : Contractive F) : Small F := by
  intro v
  rw [← quad_gram]
  exact (effect_sq h _).trans (h.le _)

omit [DecidableEq ι] in
lemma project_norm {P : Mat ι} (hs : Pᵀ = P) (hi : P * P = P) (v : ι → ℝ) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = quad P v := by rw [← quad_gram,hs,hi]

omit [DecidableEq ι] in
lemma dot_add_sq (v w : ι → ℝ) :
    (v + w) ⬝ᵥ (v + w) ≤ 2 * (v ⬝ᵥ v) + 2 * (w ⬝ᵥ w) := by
  have h := dot_nn (v-w)
  rw [dot_sub_sq] at h
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm w v]
  linarith

omit [DecidableEq ι] in
lemma dot_sub_bound (v w : ι → ℝ) :
    (v - w) ⬝ᵥ (v - w) ≤ 2 * (v ⬝ᵥ v) + 2 * (w ⬝ᵥ w) := by
  simpa only [sub_eq_add_neg,neg_dotProduct,dotProduct_neg,neg_neg] using dot_add_sq v (-w)

omit [DecidableEq ι] [DecidableEq κ] in
lemma pair_dot_full (u v : ι → ℝ) (w z : κ → ℝ) :
    pairVec u w ⬝ᵥ pairVec v z = (u ⬝ᵥ v) * (w ⬝ᵥ z) := by
  simp only [dotProduct,Fintype.sum_prod_type,pairVec,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.CubePower
