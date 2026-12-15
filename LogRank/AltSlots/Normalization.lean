module

public import LogRank.AltSlots.Spec
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Normalizing a nonzero intertwiner by its determinant
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

open scoped ComplexOrder

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {N : Subgroup G}
  (P : Table N A) (a : A)

lemma positive_pow_one {z : ℂ} {d : ℕ} (hz : 0 ≤ z) (hd : 0 < d) (he : z^d = 1) :
    z = 1 := by
  obtain ⟨hp,hi⟩ := Complex.nonneg_iff.mp hz
  have hr : (z.re:ℂ) = z := Complex.ext rfl hi
  have hx : z.re^d = (1:ℝ)^d := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,hr,he,one_pow,Complex.ofReal_one]
  exact hr.symm.trans (by rw [(pow_left_inj₀ hp zero_le_one hd.ne').mp hx,Complex.ofReal_one])

variable {W : URep N (Fin (P.dim a))}
  {T : Matrix (Fin (P.dim a)) (Fin (P.dim a)) ℂ}

/-- Any nonzero intertwiner from an irreducible has nondegenerate Gram
matrix. -/
lemma det_ne (hm : T ∈ W.inter (P.rep a)) (hn : T ≠ 0) : T.det ≠ 0 := by
  obtain ⟨z,hz⟩ := P.schur a _ (URep.inter_mul (URep.inter_adjoint hm) hm)
  have h₀ : z ≠ 0 := by
    intro he
    apply hn
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hz,he,zero_smul,Matrix.trace_zero]
  intro hzero
  have hd := congrArg Matrix.det hz
  rw [Matrix.det_mul,hzero,mul_zero,Matrix.det_smul,Matrix.det_one,mul_one] at hd
  exact pow_ne_zero _ h₀ hd.symm

lemma unitary_of_det (hm : T ∈ W.inter (P.rep a)) (hd : T.det = 1) :
    T ∈ Matrix.unitaryGroup _ ℂ := by
  obtain ⟨z,hz⟩ := P.schur a _ (URep.inter_mul (URep.inter_adjoint hm) hm)
  have hp := (Matrix.posSemidef_conjTranspose_mul_self T).diag_nonneg
    (i := ⟨0,P.pos a⟩)
  rw [hz,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at hp
  have he := congrArg Matrix.det hz
  rw [Matrix.det_mul,Matrix.det_conjTranspose,hd,star_one,one_mul,Matrix.det_smul,
    Fintype.card_fin,Matrix.det_one,mul_one] at he
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,hz,
    positive_pow_one hp (P.pos a) he.symm,one_smul]

lemma normalized (hm : T ∈ W.inter (P.rep a)) (hn : T ≠ 0) :
    ∃ V : Matrix.unitaryGroup (Fin (P.dim a)) ℂ,
      V.val ∈ W.inter (P.rep a) ∧ V.val.det = 1 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (T.det)⁻¹ (P.pos a)
  have hd : (z • T).det = 1 := by
    rw [Matrix.det_smul,Fintype.card_fin,hz,inv_mul_cancel₀ (det_ne P a hm hn)]
  have hi := (W.inter (P.rep a)).smul_mem z hm
  exact ⟨⟨z • T,unitary_of_det P a hi hd⟩,hi,hd⟩

end LogRank.AltSlots
