module
public import LogRank.TangentFinish.Channels

/-! Combining a generic anchor with a conditional event on an independent mark. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {s : ℕ} {P : X → Prop} {Q : X → X → Prop}

lemma Usual.expected (h : Usual μ q s P) {f : X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ x, 0 < μ x → f x ≤ b) (hp : ∀ x, 0 < μ x → P x → f x ≤ a) :
    μ.E f ≤ a + b * exp (-(q^s)) := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hb))
  rw [Law.prob_E,← Law.E_mul_left,← μ.E_const a,← Law.E_add]
  apply μ.E_mono
  intro x hx
  by_cases h' : P x
  · simp only [h',not_true_eq_false,ite_false,mul_zero,add_zero]
    exact hp x hx h'
  · rw [ite_eq_left h',mul_one]
    exact (hf x hx).trans (le_add_of_nonneg_left ha)

lemma Usual.independent (h : Usual μ q (s+1) P) (r : Room k q)
    (hv : ∀ y, 0 < μ y → P y → Usual μ q (s+1) (fun x => Q x y)) :
    Usual (μ.samples Bool) q s (fun w => Q (w true) (w false)) := by
  rw [Usual,Law.prob_E]
  rw [samples_bool μ (fun x y => @ite ℝ (¬Q x y) (Classical.propDecidable _) 1 0)]
  apply le_trans _ (r.pair s)
  have ht := h.expected (f:=fun y => μ.prob (fun x => ¬Q x y)) (b:=1)
    (exp_pos (-(q^(s+1)))).le zero_le_one (fun _ _ => μ.prob_le_one _) hv
  simp only [one_mul,Law.prob_E] at ht
  exact ht
end LogRank.TangentArity.Cut
