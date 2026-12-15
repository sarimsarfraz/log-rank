module

public import LogRank.ScaleTransfer.FamilyCost
public import LogRank.ScaleBundle.Principle

/-! Applying the two-marginal estimate to a common selected level. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}
variable {k : ℕ}

namespace Regime

variable (r : Regime K D R e τ F d S J u q selectionPower)

include r

lemma stack_growth : (stackBudget S:ℝ)^128 ≤ K^((e/8)/32) := by
  rw [stackBudget,Nat.cast_pow,← pow_mul]
  exact (pow_le_pow_right₀ r.one (by decide : 400000*128 ≤ selectionPower)).trans r.growth

lemma samples_le : (sampleCount S:ℝ) ≤ K := by
  have hk : 1 ≤ K := by linarith only [r.size]
  refine ((r.samples_fit.upper (by decide)).trans r.growth).trans ?_
  exact (rpow_le_rpow_of_exponent_le hk
    (by linarith only [r.prob_le] : (e/8)/32 ≤ 1)).trans_eq (rpow_one _)

lemma stack_fit (o : Operators N Y C K D R S)
    (hk : k ≤ rounds S) (hl : logCard l ≤ listCost S k) :
    Budget (stackBudget S) q (Fintype.card (Fin (sampleCount S) × l))
      (Fintype.card (Fin (sampleCount S) → Option Y.J)) (Fintype.card N.J)
      F (stackLimit S) (rate u D (e/8)) := by
  have hb : (10:ℝ)^100 ≤ stackBudget S := r.big.trans r.stack_big
  have h₁ : 1 ≤ R := by linarith only [r.op]
  have h₂ : 0 ≤ rate u D (e/8) := by
    have he := r.prob
    have hd : 0 < D := zero_lt_one.trans_le r.dim
    unfold rate
    positivity
  refine ⟨by exact_mod_cast hb,r.slack,r.slack_le.trans r.stack_big,
    h₁.trans r.stack_lower,r.stack_size,h₂,r.rate_le.trans r.stack_big,
    r.precision_inv.trans r.stack_big,r.factor.trans r.stack_big,?_,?_,
    o.output.trans r.stack_big⟩
  · rw [stackBudget,Nat.cast_pow]
    exact (r.samples_fit.finType.prodType (r.list_small hk hl)).upper (by decide)
  rw [stackBudget,Nat.cast_pow]
  have hy := Fits.small r.two (logCard_nn Y.J) o.second
  exact (r.samples_fit.finFun hy.optType r.four).upper (by decide)

omit r in
theorem bundle_at (r : Regime K D R e τ F d S J u (Fintype.card P) selectionPower)
    (o : Operators N Y C K D R S)
    (hk : k ≤ rounds S) (hl : logCard l ≤ listCost S k)
    (ha : ∀ i, Y.adm (family l i))
    (μ : Law X) {j : Fin (J+1)}
    {p : X → Fin (sampleCount S) → H → ℝ} {y : X → Fin (sampleCount S) → G → ℝ}
    (hp : ∀ x, 0 < μ x → Candidate N Y C (family l) F (d*F^j.val)
      (levelScore τ F j) (p x) (y x)) :
    ∃ b : Fin (sampleCount S) → G → ℝ, (∀ i, Y.adm (b i)) ∧
      exp (-(K^(e/8)/2)) < μ.prob (fun x => Violates N C (d*F^j.val) (p x) b) := by
  have hi : 1/(d*F^j.val) ≤ S :=
    (one_div_le_one_div_of_le r.tol (r.alpha_lower j)).trans r.tol_inv
  have ht : 1/levelScore τ F j ≤ S :=
    (one_div_le_one_div_of_le r.signal (r.level_lower j)).trans r.signal_inv
  exact bundle_principle r.size r.dim (by have := r.prob; positivity)
    r.power r.stack_growth o.left o.right (by linarith only [r.op]) r.samples_pos
    r.samples_le (r.alpha_pos j) (r.level_pos j) ((mul_assoc _ _ _).symm.le.trans (r.margin j (Nat.le_of_lt_succ j.isLt)))
    r.stack_lower (r.input_cost (r.alpha_pos j) hi) (r.input_cost (r.level_pos j) ht)
    (r.stack_fit o hk hl) (r.swapped_count hk hl) o.op o.ybound o.nbound ha hp

end Regime

end LogRank.ScaleTransfer.Coord
