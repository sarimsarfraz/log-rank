module
public import LogRank.TangentFinish.Tests

/-! Stability of all polynomial tests under phases and finite sums. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

open Transport

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {f : (A → I) → ℂ} {H B : ℝ}

variable {J : Type} [Fintype J] {g : J → (A → I) → ℂ} {K : ℝ}

lemma Tests.mono (h : Tests f H B) (hk : H ≤ K) (hb : 0 ≤ B) :
    Tests f K B :=
  ⟨fun x => (h.1 x).trans hk,fun T ht x =>
    (h.2 T ht x).trans (mul_le_mul_of_nonneg_right hk (by positivity))⟩

lemma Tests.scale (h : Tests f H B) {c : ℂ} (hc : ‖c‖ = 1) :
    Tests (c • f) H B := by
  constructor
  · intro x
    change ‖(c • f) ⬝ᵥ Transport.word x.val‖ ≤ _
    rw [smul_dotProduct,smul_eq_mul,norm_mul,hc,one_mul]
    exact h.1 x
  · intro T ht x
    have he : Transport.jet (c • f) T x.val = c • Transport.jet f T x.val := by
      funext b
      simp only [Transport.jet,Transport.part,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp only [mul_assoc,mul_zero]
    rw [he,cnorm_smul,hc,one_mul]
    exact h.2 T ht x

lemma Tests.sum (hg : ∀ i, Tests (g i) H B) :
    Tests (∑ i, g i) (Fintype.card J * H) B := by
  constructor
  · intro x
    change ‖(∑ i, g i) ⬝ᵥ Transport.word x.val‖ ≤ _
    rw [sum_dotProduct]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (s:=univ) (fun i _ => (hg i).1 x)).trans
    simp only [sum_const,card_univ,nsmul_eq_mul,le_refl]
  · intro T ht x
    have he : Transport.jet (∑ i, g i) T x.val = ∑ i, Transport.jet (g i) T x.val := by
      funext b
      simp only [Transport.jet,Transport.part,Finset.sum_apply,Finset.sum_mul]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun i a =>
        if b = Transport.trim T a then g i a * ∏ j ∈ Tᶜ, x.val (a j) else 0)]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp only [Finset.sum_const_zero]
    rw [he]
    apply (cnorm_sum _ _).trans
    apply (sum_le_sum (s:=univ) (fun i _ => (hg i).2 T ht x)).trans
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_assoc,le_refl]
end LogRank.TangentArity.Cut
