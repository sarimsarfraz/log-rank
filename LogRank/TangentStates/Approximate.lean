module
public import LogRank.TangentStates.Spec
public import LogRank.ScaleCuts.Order
public import LogRank.ScaleNuclear.Root

/-! A rare-effect implication gives an approximate factorization of square roots. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {M α : ℝ}

lemma Rare.order (h : Rare R Z M α) (hM : 1 ≤ M) :
    ∃ A : Mat ι, A.PosSemidef ∧ A.trace ≤ M^(-α) ∧ Dom R.A (M • Z.A + A) := by
  have hm : 0 < M := by linarith
  refine ScaleCuts.order_of_trace R.psd Z.psd hm.le ?_
  intro T ht
  have hw : Contractive (Tᵀ * T) := by
    apply of_dom_one (gram_psd T)
    intro v
    rw [quad_gram,quad_one]
    exact ht v
  by_cases hh : (Tᵀ*T*Z.A).trace ≤ 1/M
  · exact (h _ hw hh).trans (le_add_of_nonneg_left
      (mul_nonneg hm.le (psd_pair hw.1 Z.psd)))
  · have h₁ := (Dom.of_psd hw.2).pair R.psd
    rw [one_mul,R.tr] at h₁
    have h₂ := (div_lt_iff₀ hm).mp (not_le.mp hh)
    linarith only [h₁,h₂,rpow_pos_of_pos hm (-α)]

theorem Rare.approximate (h : Rare R Z M α) (hM : 1 ≤ M) :
    ∃ T : Mat ι, Small T ∧ hs2 (root R.psd - T * (√M • root Z.psd)) ≤ M^(-α) := by
  obtain ⟨A,ha,htr,hd⟩ := h.order hM
  have hm : 0 ≤ M := by linarith
  have hb := (Z.psd.smul hm).add ha
  let B := root hb
  let P := √M • root Z.psd
  have hs : Bᵀ = B := root_symm _
  have hx : B*B = M • Z.A + A := root_mul _
  have hp : P.PosSemidef := (root_psd _).smul (sqrt_nonneg _)
  have hy : P*P = M • Z.A := by
    unfold P
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_self_sqrt hm,root_mul]
  have he : hs2 (B-P) ≤ M^(-α) := by
    refine (ScaleNuclear.ps_test (root_psd hb) hp).trans ?_
    rw [show root hb * root hb = _ from root_mul hb,hy,add_sub_cancel_left,
      ScaleNuclear.psd_eq ha]
    exact htr
  have hh : Dom (root R.psd * (root R.psd)ᵀ) (B * Bᵀ) := by
    rw [root_symm,root_mul,hs,hx]
    exact hd
  obtain ⟨heq,ht⟩ := factor hh
  refine ⟨_,ht.transpose,?_⟩
  have hu := congrArg Matrix.transpose heq
  rw [transpose_mul,hs,root_symm] at hu
  have hz := ht.transpose.hs_left (B-P)
  rw [Matrix.mul_sub,hu] at hz
  exact hz.trans he

end LogRank.TangentStates
