module
public import LogRank.Balance.Fixed
public import LogRank.BalanceWalk
public import LogRank.MarkedRows.Loss

/-! A balanced probability and a scalar multiplier for each two-letter sum. -/
@[expose] public section
noncomputable section
namespace LogRank.Balance
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]
open MarkedRows
open Stretched (small absorb_exp)

variable {p μ : Law M} {d D n : ℕ} {K L : ℝ}

omit [AddCommMonoid M] in
theorem Close.small (h : Close p μ L) (hp : Stretched.small p K d) :
    Stretched.small μ K d := by
  simpa only [Stretched.small,h.1] using hp

omit [AddCommMonoid M] in
theorem support_price (h : Scale d D n K L) (hh : log K ≤ 10^20*(D:ℝ)^3)
    (hp : small p K d) :
    log ((univ.filter fun a => 0 < p a).card:ℝ) ≤ 10^25*(D:ℝ)^4 := by
  obtain ⟨x,hx⟩ := p.exists_pos
  have hc := card_pos.mpr (show (univ.filter (fun a => 0 < p a)).Nonempty from
    ⟨x,mem_filter.mpr ⟨mem_univ x,hx⟩⟩)
  refine (log_le_log (Nat.cast_pos.mpr hc) hp).trans ?_
  rw [log_pow]
  have hd : (d:ℝ) ≤ D := by linarith only [h.dD,h.d1]
  refine (mul_le_mul hd hh (log_nonneg h.hk) (Nat.cast_nonneg _)).trans ?_
  linarith only [h.D4,h.D3,h.D2,h.D1]

theorem step_cap (h : Scale d D n K L) {i : ℕ} (hi : i < ⌈exp (500*(D:ℝ))⌉₊) :
    ((i+1:ℕ):ℝ) ≤ exp (10^6*(D:ℝ)) := by
  have hi' := Nat.lt_ceil.mp hi
  push_cast
  have he : 2 * exp (500*(D:ℝ)) ≤ exp (10^6*(D:ℝ)) :=
    absorb_exp (by linarith only [h.D1])
  linarith only [hi',he,add_one_le_exp (500*(D:ℝ)),h.D1]

def Stable (p : Law M) (d : ℕ) (K L : ℝ) : Prop :=
  ∀ μ, Close p μ L → MonoidHeat.ShortBound μ K d ∧ MonoidRows.Decoder μ K

theorem factor (h : Scale d D n K L) (hh : log K ≤ 10^20*(D:ℝ)^3)
    (hp : small p K d) (ht : Stable p d K L) :
    ∃ (μ : Law M) (V : M → ℝ), Close p μ L ∧ (∀ a, 0 ≤ V a) ∧
      (∑ a, ∑ b, (√(μ a * μ b) - p a * p b * V (a+b))^2) ≤ exp (-190*(D:ℝ)) := by
  let N := ⌈exp (500*(D:ℝ))⌉₊
  have hn : 0 < N := Nat.ceil_pos.mpr (exp_pos _)
  have hd := Nat.one_le_cast.mp h.D1
  have hc (μ : Law M) (hμ : Close p (blend p μ) L) :
      p.H - L/2 ≤ p.E (field (blend p μ) N) := by
    obtain ⟨hb,hdec⟩ := ht _ hμ
    exact field_lower hd rfl h.hk h.hK h.hL (support_price h hh (hμ.small hp)) hdec
      (fun i hi => loss_bound h.hd h.hD h.hL h.hK h.hk (hμ.small hp) hb
        (Nat.succ_pos i) (step_cap h hi))
  obtain ⟨μ,Z,hμ,hZ,hm⟩ := fixed p hn (by linarith only [h.L1] : 4 ≤ L) hc
  have hθ := hμ.blended h.Lpos.le
  obtain ⟨V,hV,hf⟩ := amplitudes hd rfl h.hk h.hK h.hL
    (support_price h hh (hθ.small hp)) (ht _ hθ).2 hZ hm
  exact ⟨μ,V,hμ,hV,hf⟩

end LogRank.Balance
