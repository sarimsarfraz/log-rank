module
public import LogRank.BalanceBook.Book
public import LogRank.SolvableSquare.Input
public import LogRank.MonoidHeat.Short

/-!
# Stability under changes of the step law

One extra power of K in the subgroup hypothesis suffices, since
the new density ratio is at most exp(L) ≤ K. Irreducibles and their
dimensions and eigenvalue bounds remain the original ones.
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

theorem recover (ξ : Law A) (hc : Balance.Close (letters P ξ) μ L) :
    letters P (μ.push label) = μ := by
  unfold letters
  apply ext_E
  intro f
  rw [E_push,E_push]
  apply μ.E_congr
  intro a ha
  have hv := (hc.1 a).mp ha
  have hn : a ≠ bad := by rintro rfl; rw [letters_bad] at hv; exact lt_irrefl _ hv
  rw [valid_label hn]

theorem change {ξ : Law A} (h : MarkedRows.Scale d D n K L)
    (hc : Balance.Close (letters P ξ) μ L) (S : Finset A)
    (ht : P.DegreeNoFold ξ S (K^501) (K^501)⁻¹) :
    P.DegreeNoFold (μ.push label) S (K^500) (K^500)⁻¹ := by
  intro H hH
  obtain ⟨F,hF,hb⟩ := ht H (hH.trans (pow_le_pow_right₀ h.hk (by decide)))
  have he : exp L ≤ K := (le_log_iff_exp_le h.Kpos).mp (by linarith only [h.KL,h.L1])
  have hh (a) : μ.push label a ≤ K * ξ a := by
    rw [← letters_apply (P := P) (μ.push label) a, recover ξ hc]
    refine (hc.2 _).trans ?_
    rw [letters_apply]
    exact mul_le_mul_of_nonneg_right he (ξ.nn a)
  refine ⟨F,hF,(sum_le_sum fun a _ => hh a).trans ?_⟩
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hb h.Kpos.le).trans_eq ?_
  rw [show (501:ℕ) = 500+1 by rfl,pow_succ,mul_inv,mul_left_comm,mul_inv_cancel₀ h.Kpos.ne',mul_one]

theorem ready (h : MarkedRows.Scale d D n K L) (f : G → Bool)
    (hr : (productMatrix f).rank ≤ r) (hb : (r:ℝ) ≤ K^d)
    (ht : P.DegreeNoFold (P.probability f) (P.active (value f)) (K^501) (K^501)⁻¹)
    (hc : Balance.Close (letters P (base P f)) μ L) :
    ∃ ξ : Law A, letters P ξ = μ ∧ Data P ξ (P.active (value f)) r K := by
  have hξ := recover (base P f) hc
  have hr' := (Products.rank_pos f).trans_le hr
  have hu := (P.degree_le_real_rank f).trans hr
  have hk := log_le_sub_one_of_pos h.Kpos
  have hbig : 1000 ≤ K := by linarith only [hk,h.logK]
  have hsmall : log r ≤ K^2 := by
    refine (log_le_log (by positivity) hb).trans ?_
    rw [log_pow,sq]
    exact mul_le_mul (by linarith only [hk,h.KL,h.L1,h.dD,h.D2,h.hL,h.d1])
      (by linarith only [hk]) (log_nonneg h.hk) h.Kpos.le
  refine ⟨μ.push label,hξ,hbig,hr',hsmall,?_,?_,?_,?_,change h hc _ ht⟩
  · refine le_trans ?_ hu
    simpa using sum_le_sum (s := P.active (value f)) fun a _ => P.pos a
  · intro a ha
    rw [← letters_apply (P := P) (μ.push label) a,hξ] at ha
    have hy := (hc.1 _).mp ha
    rw [letters_apply] at hy
    exact (P.active_iff f a).mpr hy.ne'
  · exact fun a ha => (single_le_sum (f := P.dim) (fun _ _ => Nat.zero_le _) ha).trans hu
  · intro a ha g z v hv he
    obtain ⟨hf,ho⟩ := P.eigen_order f a ha g z v hv he
    exact ⟨hf,ho.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))⟩

variable [Fact (Sections.Small G (K^7))]

theorem robust (h : MarkedRows.Scale d D n K L) (f : G → Bool)
    (hr : (productMatrix f).rank ≤ r) (hb : (r:ℝ) ≤ K^d)
    (ht : P.DegreeNoFold (P.probability f) (P.active (value f)) (K^501) (K^501)⁻¹) :
    Balance.Stable (letters P (base P f)) d K L := by
  intro μ hc
  obtain ⟨ξ,rfl,hd⟩ := ready h f hr hb ht hc
  exact ⟨MonoidHeat.short_bound _ h.hk h.logK h.d1 hd.separated, hd.decoder⟩

end LogRank.TwoThirds
