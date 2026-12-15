module
public import LogRank.TangentOptimize.Tariff
public import LogRank.TangentOptimize.Freeze

/-! Bounds for the initial penalty and the score decrease on removing one group. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Tariff
variable {J : ℕ} {L s H R : ℝ} (p : Tariff J L s H R)
include p
local notation "M" => magnitude J L s

lemma log_radial {ρ : ℝ} {v : Z → ℝ} (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R) (hv : vnorm v ≤ 2*H) :
    log (radial ρ v) - log (ρ^2) ≤ 13*H := by
  have htwo : PowerLimit M 1 2 :=
    PowerLimit.basic p.hlim.base (by norm_num) p.hlim.base
  have hh := ((htwo.mul p.hlim).mono (vnorm_nn _) hv).mul
    (p.rlim.mono (by positivity) hr)
  have he : radial ρ v / ρ^2 = 1+(vnorm v*ρ⁻¹)^2 := by
    rw [radial,mul_pow,vnorm_sq]
    field_simp
  rw [← log_div (radial_pos hρ v).ne' (by positivity)]
  have hc : radial ρ v / ρ^2 ≤ M^13 := by
    rw [he]
    exact ((PowerLimit.one htwo.base).add (hh.pow 2)).le
  refine (log_le_log (div_pos (radial_pos hρ v) (by positivity)) hc).trans ?_
  rw [log_pow]
  push_cast
  linarith only [p.logh,p.hp]

lemma raw_charge {ρ : ℝ} {v : Z → ℝ} (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R) (hv : vnorm v ≤ 2*H) :
    2*J/(2*H^2) + charge H ρ v ≤ debit J s := by
  have hh := p.hp
  have htop : 2*J + (log (radial ρ v)-log (ρ^2)) ≤ 14*H := by
    linarith only [p.hj,p.log_radial hρ hr hv]
  rw [charge,← add_div]
  refine (div_le_div_of_nonneg_right htop (by positivity : 0 ≤ 2*H^2)).trans ?_
  rw [debit]
  field_simp
  linarith only [p.weight_low,p.jp]

lemma charge_bound {ρ : ℝ} {v : Z → ℝ} (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R)
    (hv : vnorm v ≤ 2*H) : charge H ρ v ≤ debit J s :=
  (le_add_of_nonneg_left (by positivity)).trans (p.raw_charge hρ hr hv)

lemma candidate (u t : Y → ℝ) {x : V → ℝ} {ρ : ℝ} {v : Z → ℝ}
    (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R) (hv : vnorm v ≤ 2*H) (hx : x ⬝ᵥ x ≤ 2*J)
    (hs : s ≤ TangentOptimize.score u t) :
    s-debit J s ≤ baseline u t x H - charge H ρ v := by
  have he := div_le_div_of_nonneg_right hx (by positivity : 0 ≤ 2*H^2)
  unfold baseline
  linarith only [hs,he,p.raw_charge hρ hr hv]

lemma removal_cost {l : ℝ} (hl : 1 ≤ l) :
    2*(3*l*H*radius J l H s) ≤ debit J s := by
  have hh := p.hp
  have hs := p.pos
  unfold radius debit
  field_simp
  norm_num

lemma drop {u t t' : Y → ℝ} {x : V → ℝ} {l : ℝ} (hl : 1 ≤ l)
    (hh : vnorm (u-t) ≤ 1) (hd : vnorm (t-t') ≤ 3*l*H*radius J l H s) :
    baseline u t x H - debit J s ≤ baseline u t' x H := by
  have hc := p.removal_cost hl
  have hh' : 3*l*H*radius J l H s ≤ 1 := by linarith only [hc,p.debit_small,p.score]
  unfold baseline
  linarith only [score_drop hh hh' hd,hc]

end Tariff

end LogRank.TangentOptimize
