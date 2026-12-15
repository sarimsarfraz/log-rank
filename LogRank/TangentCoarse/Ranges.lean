module
public import LogRank.TangentCoarse.Factor

/-!
# Arities, level counts and the logarithm of the common cap
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {w : Base t} {f g : Plan t → ℝ}

namespace Poly

lemma plan_ratio : Poly (arityBase t) (fun p => ratio p.D) :=
  (cnst _ (by norm_num : (0:ℝ) ≤ 2)).add (dim.div (by norm_num [rate] : 0 ≤ rate))

lemma plan_J : Poly (arityBase t) (fun p => (p.J:ℝ)) := (plan_ratio.pow t.B).ceil

lemma plan_levels : Poly (arityBase t) (fun p => (levels p.D:ℝ)) := by
  have h : Poly (arityBase t) (fun p => log (100*ratio p.D)) :=
    (((cnst _ (by norm_num : (0:ℝ) ≤ 100)).mul plan_ratio).factor
      (Eventually.of_forall fun p => by linarith only [p.ratio_one])).cost
  simp only [levels,Nat.cast_add,Nat.cast_ofNat]
  exact (cnst _ (by norm_num : (0:ℝ) ≤ 10)).add ((h.div (log_nonneg (by norm_num))).ceil)

lemma plan_names : Poly (arityBase t) (fun p => p.names) :=
  (((cnst _ (by norm_num : (0:ℝ) ≤ 10^8)).mul
    ((dim.add (cnst _ zero_le_one)).pow 2)).add
    ((cnst _ (by norm_num : (0:ℝ) ≤ 2)).mul plan_levels)).add (cnst _ (by norm_num))

lemma plan_b : Poly (arityBase t) (fun p => p.b) :=
  (cnst _ (by norm_num : (0:ℝ) ≤ 4)).mul
    ((cnst _ (by norm_num : (0:ℝ) ≤ 2)).add plan_names)

lemma inv_charge : Poly (arityBase t) (fun p => p.charge⁻¹) := by
  simp only [Plan.charge,one_div,inv_inv]
  exact (cnst _ (by norm_num : (0:ℝ) ≤ 1000)).mul (plan_levels.add (cnst _ zero_le_one))

lemma to_small (h : Poly (arityBase t) f) (h₁ : ∀ p, 1 ≤ f p) : SmallCost f :=
  h.small.factor (Eventually.of_forall h₁)

end Poly

namespace Factor

lemma logK : SmallCost (fun p : Plan t => log p.K) := by
  have h : SmallCost (fun p : Plan t => 2+log p.K) :=
    ⟨Eventually.of_forall fun p => by linarith only [p.logK_nn],Poly.loglog⟩
  refine h.le ?_ (Eventually.of_forall fun _ => le_add_of_nonneg_left (by norm_num))
  exact (high_pow 1).mono fun p hp => p.total_one.trans (by simpa using hp.2)

lemma logM : SmallCost (fun p : Plan t => log p.m₀) := by
  refine logK.le (high_first t 1 zero_le_one) ?_
  exact (high_pow 1).mono fun p hp => by
    have hh : log p.m₀ ≤ p.total := by
      have hs := p.hσ
      exact (le_add_of_nonneg_left (zero_le_one.trans p.small_one)).trans
        (le_add_of_nonneg_right (by positivity))
    exact hh.trans (by simpa using hp.2)

lemma m₀ : Moderate (fun p : Plan t => (p.m₀:ℝ)) :=
  ⟨Eventually.of_forall Plan.m1,Poly.logM⟩

lemma dim : SmallCost (fun p : Plan t => p.D) := Poly.dim.to_small Plan.d1

lemma plan_J : SmallCost (fun p : Plan t => (p.J:ℝ)) :=
  Poly.plan_J.to_small fun p => by
    have hh : (2:ℝ) ≤ p.J := by exact_mod_cast p.arity
    linarith only [hh]

lemma plan_levels : SmallCost (fun p : Plan t => (levels p.D:ℝ)) :=
  Poly.plan_levels.to_small fun p => by
    rw [levels,Nat.cast_add,Nat.cast_ofNat]
    exact (by norm_num : (1:ℝ) ≤ 10).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma plan_names : SmallCost (fun p : Plan t => p.names) :=
  Poly.plan_names.to_small fun p => by
    unfold Plan.names
    linarith only [sq_nonneg (p.D+1),Nat.cast_nonneg (α := ℝ) (levels p.D)]

lemma plan_b : SmallCost (fun p : Plan t => p.b) := Poly.plan_b.to_small Plan.b_one

lemma inv_charge : SmallCost (fun p : Plan t => p.charge⁻¹) :=
  Poly.inv_charge.to_small fun p =>
    (one_le_inv₀ p.charge_pos).mpr (p.charge_le.trans (by norm_num))

lemma cap : Moderate (fun p : Plan t => p.cap) :=
  m₀.rpow (Poly.plan_ratio.small.big.pow ((t.B+4)*(t.A+20)))

lemma log_cap : SmallCost (fun p : Plan t => log p.cap) := by
  have h := ((Poly.plan_ratio (t := t)).to_small Plan.ratio_one).pow ((t.B+4)*(t.A+20))
  refine (h.mul logM).agree (Eventually.of_forall fun p => ?_)
  exact (log_rpow (zero_lt_one.trans_le p.m1) (ratio p.D^p.capExp)).symm

lemma inverse_beta : Moderate (fun p : Plan t => p.β⁻¹) := by
  simp only [Plan.β,inv_inv]
  exact cap.pow _

lemma rounds : Moderate (fun p : Plan t => (p.rounds:ℝ)) := by
  simp only [Plan.rounds,Nat.cast_add,Nat.cast_one]
  exact (cap.pow 2).ceil.add (cnst _ le_rfl)

lemma inv_delta : SmallCost (fun p : Plan t => p.δ⁻¹) := by
  have h : SmallCost (fun p : Plan t => 2/p.δ) := by
    refine ⟨Eventually.of_forall (fun p => ?_), (Poly.basic _).below Plan.logδ_nn ?_⟩
    · rw [le_div_iff₀ p.hδ]
      linarith only [p.hδ']
    · exact fun p => le_add_of_nonneg_left (add_nonneg p.d0.le p.loglog_nn)
  exact h.below (fun p => (one_le_inv₀ p.hδ).mpr (p.hδ'.trans (by norm_num)))
    (fun p => by rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) p.hδ.le)

lemma inv_lower : SmallCost (fun p : Plan t => (lowerScale p.K p.D p.δ)⁻¹) := by
  have hc := cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 1000)
  have h₁ := cnst (seedBase t) le_rfl (a := 1)
  refine (((hc.mul (dim.add h₁)).mul (h₁.add logK)).mul inv_delta).agree
    (Eventually.of_forall fun p => ?_)
  rw [lowerScale,inv_div,div_eq_mul_inv]

lemma normalizer : SmallCost (fun p : Plan t => p.normalizer) :=
  (cnst _ (by norm_num : (1:ℝ) ≤ 2)).add inv_lower

lemma growth : SmallCost (fun p : Plan t => p.G₀) := by
  have hc := Poly.cnst (seedBase t) (zero_le_one.trans t.hC)
  have he := (hc.mul (((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 5)).mul Poly.dim.small).add
    (Poly.cnst _ zero_le_one))).div (by norm_num [rate] : 0 ≤ rate)
  exact (cnst _ (by norm_num : (1:ℝ) ≤ 10000)).mul he.exp

lemma inverse_score : SmallCost (fun p : Plan t => p.s⁻¹) := by
  simp only [Plan.s,inv_inv]
  exact ((cnst _ (by norm_num : (1:ℝ) ≤ 10^6)).mul growth).pow 4

end Factor
end LogRank.TangentCoarse

