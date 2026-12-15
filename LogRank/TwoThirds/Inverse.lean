module
public import LogRank.TwoThirds.Restriction
public import LogRank.TwoThirds.InverseSpec

/-!
# The restriction principle at logarithmic threshold quadratic in d

The sign identity supplies cancellation. Its exceptional term is the
probability of a reducible pair. Both terms are smaller than the
lower bound from marked records when the Fourier magnitude exceeds K.
-/
@[expose] public section
noncomputable section
namespace LogRank.TwoThirds
open Entropy Entropy.Law MonoidTest Finset Real GroupEntropy CharacterMonoid CharacterMonoid.Key
open Table (value)
open Stretched (small)
open SolvableSquare (base tone letters_bad letters_apply)
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {p μ : Law (Key P)} {u : Key P → G → ℂ} {d D n r : ℕ} {K L : ℝ}
open SolvableSquare (cancellation bundle coeff_tone size_tone law_small)
variable [Fact (Sections.Small G (K^7))]

theorem from_sign {I : Type} [Fintype I] [DecidableEq I]
    (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (hh : log K ≤ 10^20*(D:ℝ)^2) (f : G → Bool)
    (hr : (productMatrix f).rank ≤ r) (hb : (r:ℝ) ≤ K^d)
    (ht : P.DegreeNoFold (P.probability f) (P.active (value f)) (K^501) (K^501)⁻¹) :
    P.magnitude (value f) ≤ K := by
  let η := letters P (base P f)
  have hself : Balance.Close η η L := ⟨fun _ => Iff.rfl,fun a =>
    le_mul_of_one_le_left (η.nn a) (one_le_exp_iff.mpr h.Lpos.le)⟩
  have hg : LongProducts η K L := by
    intro μ hc m hm
    obtain ⟨ξ,rfl,he⟩ := ready h f hr hb ht hc
    exact (Law.prob_mono _ fun _ hx => not_not.mp hx).trans (he.rare_bad hm)
  have hp : small η K d := by
    obtain ⟨ξ,he,hξ⟩ := ready h f hr hb ht hself
    rw [← he]
    exact law_small _ hξ hb
  have hl := cannot_cancel h hh hp (robust h f hr hb ht) hg (coeff_tone P f)
    (fun _ ha => size_tone P f ha)
  by_contra! hc
  have he : ((2:ℕ):ℝ) ≤ K^3 := by
    push_cast
    exact (show 2 ≤ K by linarith only [h.logK,log_le_sub_one_of_pos h.Kpos]).trans
      (le_self_pow₀ h.hk (by decide))
  have h₁ : (P.magnitude (value f))⁻¹ ^ 2 ≤ K⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (h.Kpos.trans hc).le) (inv_anti₀ h.Kpos hc.le) _
  have h₂ : (MonoidHeat.walk η 2).prob (fun w => w = bad) ≤ (K^400)⁻¹ := by
    simpa using hg η hself 2 he
  exact hl.not_ge ((cancellation P f).trans ((add_le_add h₁ h₂).trans (BalanceBook.costs h).2))

theorem inverse : Inverse := by
  intro G A _ _ _ _ P f r d K hr hd hk hl hh hb ht
  let D := 10^11*d
  have he : (D:ℝ) = 10^11 * (d:ℝ) := by unfold D; push_cast; norm_num
  rw [← he] at hl hh
  obtain ⟨n,L,h⟩ := scale_exists hd (D := D) rfl hk hl
  rw [← Fintype.card_fin n] at h
  exact from_sign h hh f hr hb ht

end LogRank.TwoThirds
