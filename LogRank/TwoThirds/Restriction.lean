module
public import LogRank.TwoThirds.Robust
public import LogRank.LocalRecord.Uniform
public import LogRank.MarkedRows.Recovery
public import LogRank.MarkedPoly

/-!
# A quantitative restriction theorem for unit Fourier blocks

The analytic statement is independent of solvability. The assumptions
are the short observation, complement decoder and long irreducibility
estimates for laws with the same support and bounded density.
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
open MonoidRows
open SolvableSquare (bundle)

def LongProducts (p : Law (Key P)) (K L : ℝ) : Prop :=
  ∀ μ, Balance.Close p μ L → RareBad μ K (fun w => w ≠ bad)

theorem cannot_cancel {I : Type} [Fintype I] [DecidableEq I]
    (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (hh : log K ≤ 10^20*(D:ℝ)^2) (hp : small p K d) (ht : Balance.Stable p d K L)
    (hg : LongProducts p K L)
    (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < p a → size (u a) = 1) :
    exp (-20*L) < ∑ a, size (bundle p u a) := by
  by_contra! hc
  have hself : Balance.Close p p L :=
    ⟨fun _ => Iff.rfl,fun a => le_mul_of_one_le_left (p.nn a) (one_le_exp_iff.mpr h.Lpos.le)⟩
  have hr : (MonoidHeat.walk p 2).prob (fun w => w = bad) ≤ (K^400)⁻¹ := by
    have he : ((2:ℕ):ℝ) ≤ K^3 := by
      push_cast
      exact (show 2 ≤ K by linarith only [h.logK,log_le_sub_one_of_pos h.Kpos]).trans
        (le_self_pow₀ h.hk (by decide))
    simpa using hg _ hself 2 he
  obtain ⟨μ,B,hμ,hB⟩ := BalanceBook.exists_book h hh hp ht hu hn hr hc
  obtain ⟨hb,hdec⟩ := ht μ hμ
  have hw := short_to_weak hb
  have hs := hμ.small hp
  obtain ⟨book,hbook⟩ := MarkedRows.good_book h hs hb
  obtain ⟨r,v,hl⟩ := LocalRecord.localize h hs hw hdec (hg μ hμ) hu hbook
  exact MarkedPoly.impossible_key h hh hs hw hdec (hg μ hμ) hu
    (fun a ha => hn _ ((hμ.1 _).mp ha)) hB hbook hl

theorem scale_exists (hd : 1 ≤ d) (hD : D = 10^11*d) (hk : 1 ≤ K)
    (hl : 10^15*(D:ℝ)^2 ≤ log K) :
    ∃ n L, MarkedRows.Scale d D n K L := by
  have hd' : (1:ℝ) ≤ D := Nat.one_le_cast.mpr (by rw [hD]; omega)
  let a := exp (100*(D:ℝ))
  refine ⟨⌈a⌉₊,_,hd,hD,rfl,hl,hk,Nat.le_ceil _,?_⟩
  have ha : 1 ≤ a := one_le_exp_iff.mpr (by linarith only [hd'])
  exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    ((show a+1 ≤ 2*a by linarith only [ha]).trans
      (Stretched.absorb_exp (by linarith only [hd'])))

theorem restriction (hd : 1 ≤ d) (hD : D = 10^11*d) (hk : 1 ≤ K)
    (hl : 10^15*(D:ℝ)^2 ≤ log K) (hh : log K ≤ 10^20*(D:ℝ)^2)
    (hL : L = 10^4*(D:ℝ)^2) (hp : small p K d)
    (ht : Balance.Stable p d K L) (hg : LongProducts p K L)
    (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < p a → size (u a) = 1) :
    exp (-20*L) < ∑ a, size (bundle p u a) := by
  obtain ⟨n,l,h⟩ := scale_exists hd hD hk hl
  rw [show l = L from h.hL.trans hL.symm, ← Fintype.card_fin n] at h
  exact cannot_cancel h hh hp ht hg hu hn

end LogRank.TwoThirds
