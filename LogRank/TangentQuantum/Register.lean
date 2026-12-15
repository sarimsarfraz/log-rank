module
public import LogRank.TangentQuantum.Coherent
public import LogRank.TangentQuantum.Filter

/-! A tilted operator norm controls the success probability on an independent pair. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def regroup (A : Matrix (U × Y × S) E ℝ) : Matrix ((U × Y) × S) E ℝ :=
  Matrix.of fun i j => A (i.1.1,i.1.2,i.2) j

lemma regroup_op {A : Matrix (U × Y × S) E ℝ} {L : ℝ} (h : Op A L) :
    Op (regroup A) L := by
  have he : regroup A = push (Equiv.prodAssoc U Y S).symm * A := by
    ext i j
    rw [push_mul_apply]
    rfl
  rw [he]
  exact (Op.push (Equiv.prodAssoc U Y S).symm.injective).on_left h

lemma regroup_trace [DecidableEq U] (A : Matrix (U × Y × S) E ℝ)
    (D : Mat Y) (Q : Mat S) :
    (regroup A * (regroup A)ᵀ * (((1 : Mat U) ⊗ₖ D) ⊗ₖ Q)).trace =
    (marg (A * Aᵀ) * (D ⊗ₖ Q)).trace := by
  rw [← trace_marg]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.transpose_apply, regroup, Matrix.of_apply, kron_entry, mul_assoc]

omit [Fintype U] [Fintype Y] [Fintype S] in
lemma regroup_act (A : Matrix (U × Y × S) E ℝ) (v : E → ℝ) (u : U) (y : Y) (s : S) :
    (regroup A *ᵥ v) ((u,y),s) = (A *ᵥ v) (u,y,s) := rfl

lemma trace_tilt [DecidableEq U] {A : Matrix (U × Y × S) E ℝ}
    (ht : Op (√(Fintype.card U : ℝ) • tilt A) 1)
    (s : Signal μ S) {D : Mat Y} (hd : D.PosSemidef)
    (hu : 0 < Fintype.card U) {a : ℝ} (ha : 0 ≤ a)
    {G : Mat (U × Y)} (hg : G.PosSemidef)
    (hdom : Dom G (a • ((1 : Mat U) ⊗ₖ D))) :
    (regroup A * (regroup A)ᵀ * (G ⊗ₖ second μ s.v)).trace ≤
      a * (D.trace / Fintype.card U) := by
  have hp : 0 < (Fintype.card U : ℝ) := by exact_mod_cast hu
  have hs := second_psd μ s.v
  have hw : (second μ s.v).trace = 1 := s.ensemble.state.tr
  have ht' := (marg_of_tilt ht).pair (kron_psd hd hs)
  rw [trace_mul_comm, trace_mul_comm (D ⊗ₖ _), Matrix.smul_mul, Matrix.smul_mul,
    trace_smul, trace_smul, one_pow, Matrix.one_mul, trace_kronecker,
    smul_eq_mul, smul_eq_mul, hw, mul_one, one_mul] at ht'
  have h₁ := kron_dom hg hs ((kron_psd PosSemidef.one hd).smul ha)
    hs hdom (Dom.refl _)
  have h₂ := h₁.pair (gram_psd (regroup A)ᵀ)
  rw [transpose_transpose, trace_mul_comm, trace_mul_comm (_ ⊗ₖ second μ s.v),
    Matrix.smul_kronecker, Matrix.mul_smul, trace_smul, smul_eq_mul, regroup_trace] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
    (by rw [mul_comm]; exact ht')) ha)

end LogRank.TangentQuantum
