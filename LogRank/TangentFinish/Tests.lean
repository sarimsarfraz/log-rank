module
public import LogRank.TangentArity.Grouping

/-! Contractions of short vectors against arbitrary repeated word tests. -/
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

def Tests (f : (A → I) → ℂ) (H B : ℝ) : Prop := Pure f H ∧ JetBound f H B

omit [DecidableEq I] in
lemma word_norm (x : Ball I) :
    cnorm (Transport.word (A:=A) x.val) ≤ 1 := by
  apply (cnorm_iff zero_le_one).mpr
  simp only [Transport.word,norm_prod,← prod_pow]
  rw [← Fintype.prod_sum (fun (_ : A) i => ‖x.val i‖^2)]
  simp only [prod_const,← cnorm_sq,one_pow]
  exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (cnorm_nn _) x.property)

lemma jet_norm (f : (A → I) → ℂ) (T : Finset A) (x : Ball I) :
    cnorm (jet f T x.val) ≤ cnorm f := by
  apply cnorm_dual_bound
  intro g hg
  let v := Coord.pair g (Transport.word (A := ↥Tᶜ) x.val)
  have hv : cnorm (v ∘ (cutWords I T)) ≤ 1 := by
    have he : cnorm (v ∘ (cutWords I T)) = cnorm v := by
      rw [cnorm,cnorm]
      exact congrArg sqrt (Fintype.sum_equiv (cutWords I T) _ _ fun _ => rfl)
    rw [he]
    unfold v
    rw [cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) (word_norm (A := ↥Tᶜ) x)).trans hg
  have he : jet f T x.val ⬝ᵥ g = f ⬝ᵥ (v ∘ (cutWords I T)) := by
    rw [Transport.jet,part_test,dotProduct]
    refine sum_congr rfl fun a _ => ?_
    change f a * (∏ i ∈ Tᶜ, x.val (a i)) * g (Transport.trim T a) =
      f a * (g (Transport.trim T a) * ∏ i : ↥Tᶜ, x.val (a i))
    rw [prod_coe_sort Tᶜ (fun i => x.val (a i))]
    ring
  rw [he]
  exact (cs _ _).trans (mul_le_of_le_one_right (cnorm_nn _) hv)

lemma Tests.unit (hf : cnorm f ≤ 1) (hh : 1 ≤ H) (hb : 1 ≤ B) : Tests f H B := by
  constructor
  · intro x
    change ‖f ⬝ᵥ Transport.word x.val‖ ≤ H
    apply (cs _ _).trans
    exact (mul_le_of_le_one_right (cnorm_nn _) (word_norm (A := A) x)).trans (hf.trans hh)
  · intro T _ x
    exact (jet_norm f T x).trans (hf.trans (hh.trans
      (le_mul_of_one_le_right (zero_le_one.trans hh) (one_le_pow₀ hb))))
end LogRank.TangentArity.Cut
