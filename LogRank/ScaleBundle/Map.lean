module

public import LogRank.ScaleBundle.Pad

/-!
# The normalized sum of corresponding input blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G U : Type} [Fintype H] [Fintype G] [Fintype U] {s : ℕ}
  {C : Matrix U (H × G) ℝ} {R Q : ℝ}

def collect (s : ℕ) (C : Matrix U (H × G) ℝ) (Q : ℝ) :
    Matrix U (Space s H × Space s G) ℝ :=
  Q⁻¹ • ∑ l : Fin s, C * (project H l ⊗ₖ project G l)

lemma norm_sum {I : Type} (a : Finset I) (v : I → U → ℝ) :
    vnorm (∑ i ∈ a, v i) ≤ ∑ i ∈ a, vnorm (v i) := by
  induction a using Finset.induction_on with
  | empty => simp [vnorm_zero]
  | @insert i a h ih =>
    rw [sum_insert h,sum_insert h]
    exact (vnorm_add _ _).trans (add_le_add le_rfl ih)

lemma collect_bound (s : ℕ) (hr : 0 ≤ R) (hc : Bound C R) (hq : 0 < Q) :
    Bound (collect s C Q) ((s:ℝ)*R/Q) := by
  intro x
  rw [collect,smul_mulVec,vnorm_scale,abs_of_pos (inv_pos.mpr hq),Matrix.sum_mulVec]
  have hh (l : Fin s) : vnorm ((C * (project H l ⊗ₖ project G l)) *ᵥ x) ≤ R*vnorm x :=
    hc.post (small_kron (project_bound _ _) (project_bound _ _)) hr x
  refine (mul_le_mul_of_nonneg_left ((norm_sum _ _).trans
    (sum_le_sum fun l _ => hh l)) (inv_nonneg.mpr hq.le)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

omit [Fintype U] in
lemma collect_mul (C : Matrix U (H × G) ℝ) (Q : ℝ)
    (x : Space s H → ℝ) (z : Space s G → ℝ) :
    collect s C Q *ᵥ prodVec x z = Q⁻¹ • ∑ l, C *ᵥ prodVec (part x l) (part z l) := by
  simp only [collect,smul_mulVec,Matrix.sum_mulVec,← mulVec_mulVec,kron_prod,project_mul]

omit [Fintype U] in
lemma collect_pad (C : Matrix U (H × G) ℝ) (Q : ℝ) (p : Fin s → H → ℝ) (y : Fin s → G → ℝ) :
    collect s C Q *ᵥ prodVec (pad p) (pad y) =
      (Q⁻¹*(s:ℝ)⁻¹) • ∑ l, C *ᵥ prodVec (p l) (y l) := by
  rw [collect_mul]
  simp only [part_pad,prodVec_scale,interval_sq,mulVec_smul,← Finset.smul_sum,smul_smul]

def exchange (C : Matrix U (H × G) ℝ) : Matrix U (G × H) ℝ :=
  C.submatrix id (Equiv.prodComm G H)

lemma exchange_bound (h : Bound C R) : Bound (exchange C) R := by
  intro x
  let e := Equiv.prodComm G H
  have he : vnorm (x ∘ e.symm) = vnorm x := by
    apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
    rw [vnorm_sq,vnorm_sq]
    exact e.symm.sum_comp (fun i => x i * x i)
  rw [exchange,submatrix_mulVec_equiv,Function.comp_id]
  exact (h _).trans_eq (congrArg (R * ·) he)

omit [Fintype U] in
lemma exchange_mul (C : Matrix U (H × G) ℝ) (x : H → ℝ) (y : G → ℝ) :
    exchange C *ᵥ prodVec y x = C *ᵥ prodVec x y := by
  rw [exchange,submatrix_mulVec_equiv,Function.comp_id]
  congr 1
  funext z
  exact mul_comm _ _

end Bundle
end LogRank.ScaleTransfer.Coord
