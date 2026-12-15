module
public import LogRank.TangentShift.Recenter
public import LogRank.TangentShift.Nuclear

/-! Normalizing a projected vector without losing more than a prescribed exponent gap. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {K a σ : ℝ} {v : X → V → ℝ}

variable {g f h : X → ℝ} {L r t : ℝ}

lemma ratio_lipschitz (hL : 0 < L) (hl : ∀ x, 0 < ν x → L⁻¹ ≤ h x)
    (hf : ∀ x, 0 < ν x → |f x| ≤ 1)
    (he : ∀ x, 0 < ν x → f x * h x = g x) : Differences ν g h f L := by
  intro x y hx hy
  rw [← inv_mul_le_iff₀ hL]
  refine (mul_le_mul_of_nonneg_right (hl x hx) (abs_nonneg _)).trans ?_
  have hp := (inv_pos.mpr hL).le.trans (hl x hx)
  have hh : h x * (f x-f y) = g x - g y - f y * (h x - h y) := by
    rw [← he x hx,← he y hy]
    ring
  rw [← abs_of_nonneg hp,← abs_mul,hh,abs_of_nonneg hp]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf y hy)

lemma normalize_threshold (hk : 2 ≤ K) (hσ : 0 < σ) (hs : 10^6/σ ≤ log K) :
    10^4 * (K^(σ/10))^2 * K^(a-σ) ≤ K^a := by
  have hp : 0 < K := by linarith
  have h₁ : (10:ℝ)^4 ≤ K^(4*σ/5) := by
    rw [rpow_def_of_pos hp]
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [(div_le_iff₀ hσ).mp hs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
    (rpow_nonneg hp.le _)).trans_eq ?_
  rw [← rpow_mul_natCast hp.le,← rpow_add hp,← rpow_add hp]
  congr 1
  push_cast
  ring

theorem normalized_scalar : NormalizedScalar := by
  intro X V U _ _ _ μ ν K a σ v A z hk hσ _ _ hs hc _ hn hA hu he
  have hp : 0 < K := by linarith
  let y := fun x => A *ᵥ v x
  have hy : Scalar μ K a y := hA.scalar hc
  have hpos (x) (hx : 0 < ν x) : 0 < vnorm (y x) :=
    lt_of_lt_of_le (by positivity) (hu x hx)
  have hv (x) (hx : 0 < ν x) : vnorm (z x) = 1 := by
    have hh := hpos x hx
    rw [he x hx,vnorm_scale,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne']
  have hq : Tails μ K a (fun x => vnorm (y x)^2) := by
    simpa only [vnorm_sq,quad_one] using hy _ (Op.one U).small
  intro B hB
  refine recenter hp (rpow_pos_of_pos hp _) (normalize_threshold hk hσ hs) (hy _ hB) hq hn
    (ratio_lipschitz (by positivity) ?_ ?_ ?_)
  · intro x hx
    have h := pow_le_pow_left₀ (rpow_nonneg hp.le _) (hu x hx) 2
    rw [← rpow_mul_natCast hp.le,show -σ/20*((2:ℕ):ℝ) = -(σ/10) by push_cast; ring,
      rpow_neg hp.le] at h
    exact h
  · exact fun x hx => bounded_quad hB (hv x hx).le
  · intro x hx
    have hh := hpos x hx
    change quad B (z x) * vnorm (y x)^2 = _
    rw [show z x = (vnorm (y x))⁻¹ • y x from he x hx,quad_scale,inv_pow]
    field_simp

end LogRank.TangentShift
