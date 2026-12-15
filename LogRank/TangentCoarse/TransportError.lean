module
public import LogRank.TangentCoarse.SmallError

/-!
# Uniform error control along all future test transports
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t} {m A : ℝ}
namespace Plan

def leftPrice (p : Plan t) :=
  1000*(p.penalty₀+1)^6*(p.top+1)^2*(p.J:ℝ)*p.G₀*p.b^2

def rightPrice (p : Plan t) :=
  p.linearCost^10*(p.top+1)^2*(1001*p.b^2)*3

lemma left_bound (p : Plan t) (hm : 1 ≤ m)
    (hA : A ≤ (p.J:ℝ)*m^(0.005:ℝ)) :
    1000*(p.penalty₀+1)^6*(p.top+1)^2*A*p.G₀*p.b^2*m^(-0.225:ℝ) ≤
      p.leftPrice / m^(0.22:ℝ) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hg := zero_lt_one.trans_le p.g_one
  have ht : 0 ≤ 1000*(p.penalty₀+1)^6*(p.top+1)^2 := by positivity
  have hw := mul_le_mul_of_nonneg_left hA ht
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw hg.le) (sq_nonneg p.b))
    (rpow_nonneg hm₀.le (-0.225:ℝ))).trans_eq ?_
  rw [leftPrice,div_eq_mul_inv,← rpow_neg hm₀.le,
    show -(0.22:ℝ) = 0.005 + -0.225 by norm_num,rpow_add hm₀]
  ring

lemma raw_plus (p : Plan t) (hm : 1 ≤ m) (hm' : m ≤ p.cap) :
    1+raw p.b m ≤ 1001*p.b^2*p.cap := by
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.b_one (n := 2)) p.cap_one
  linarith only [hh,raw_linear p hm hm']

lemma right_bound (p : Plan t) (hm : 1 ≤ m) (hm' : m ≤ p.cap) :
    p.R^10*(p.top+1)^2*(1+raw p.b m)*(p.β+p.β+p.β) ≤ p.rightPrice/p.cap := by
  have hw := mul_le_mul_of_nonneg_left (p.raw_plus hm hm')
    (by positivity : 0 ≤ p.R^10*(p.top+1)^2)
  have hβ := p.β_pos
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ p.β+p.β+p.β)).trans ?_
  have hp := p.cap_pos
  have hl : p.cap^12 * p.β ≤ 1 := by
    rw [β,← div_eq_mul_inv,div_le_one (by positivity)]
    exact pow_le_pow_right₀ p.cap_one (by decide)
  have ht : 0 ≤ p.rightPrice := by unfold rightPrice; positivity
  rw [le_div_iff₀ hp]
  refine le_trans ?_ (mul_le_of_le_one_right ht hl)
  rw [R_eq,rightPrice]
  exact le_of_eq (by ring)

lemma charge_half {a b : ℝ} (p : Plan t) (hb : 0 < b)
    (h : 2*a*p.charge⁻¹ ≤ b) : a/b ≤ p.charge/2 := by
  rw [← div_eq_mul_inv,div_le_iff₀ p.charge_pos] at h
  rw [div_le_iff₀ hb]
  linarith only [h]

end Plan

namespace Factor

lemma leftPrice : SmallCost (fun p : Plan t => p.leftPrice) := by
  have one := cnst (seedBase t) (a := 1) le_rfl
  have c := cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 1000)
  exact ((((c.mul ((penalty.add one).pow 6)).mul
    ((top.add one).pow 2)).mul plan_J).mul growth).mul (plan_b.pow 2)

lemma rightPrice : SmallCost (fun p : Plan t => p.rightPrice) := by
  have one := cnst (seedBase t) (a := 1) le_rfl
  have c := cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 1001)
  exact (((linearCost.pow 10).mul ((top.add one).pow 2)).mul
    (c.mul (plan_b.pow 2))).mul (cnst _ (by norm_num))

end Factor

lemma high_transport (t : Tools) : ∀ᶠ p in high t, ∀ m A : ℝ,
    (p.m₀:ℝ) ≤ m → m ≤ p.cap → 0 ≤ A → A ≤ (p.J:ℝ)*m^(0.005:ℝ) →
    p.overhead m A ≤ p.charge := by
  have hc := Factor.cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 2)
  have hl := ((hc.mul Factor.leftPrice).mul Factor.inv_charge).fit (by norm_num :
    (0:ℝ) < 0.22)
  have hr := ((hc.mul Factor.rightPrice).mul Factor.inv_charge).fit_one
  filter_upwards [hl,hr] with p h₁ h₂
  intro m A hm hm' _ hA
  have hm₁ := p.m1.trans hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hL := (p.left_bound hm₁ hA).trans (p.charge_half (rpow_pos_of_pos hm₀ _)
    (h₁.trans (rpow_le_rpow (Nat.cast_nonneg _) hm (by norm_num))))
  have hR := (p.right_bound hm₁ hm').trans (p.charge_half p.cap_pos
    (h₂.trans (hm.trans hm')))
  exact (add_le_add hL hR).trans_eq (add_halves _)

lemma high_costs (t : Tools) : ∀ᶠ p in high t, p.Costs := by
  filter_upwards [high_terminal t,high_scale t,high_beta t,high_mismatch t,high_raw t,
    high_transport t] with p ht hs hb hm hr hl
  exact ⟨ht,hs,hb.trans (by norm_num),hm,hr,hl⟩

lemma high_paths (t : Tools) : ∀ᶠ p in high t, p.PathChecks := by
  filter_upwards [high_costs t,high_levels t] with p hc hl
  exact ⟨hc,hl⟩

end LogRank.TangentCoarse

