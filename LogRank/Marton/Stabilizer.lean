module
public import LogRank.Marton.Submod
public import LogRank.Heat.Pinsker
public import Mathlib.GroupTheory.Index

/-! The translation stabilizer of a law when convolving gives no entropy gain. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem eq_of_KL {p q : Law A} (hac : p.AC q) (h : p.KL q ≤ 0) : p = q := by
  have h₁ : (∑ i, |p i - q i|)^2 ≤ 4*p.KL q :=
    pinsker p q p.nn q.nn p.total q.total hac
  have h₂ : ∑ i, |p i - q i| = 0 := by nlinarith
  ext i
  have hi := single_le_sum (f := fun j => |p j - q j|) (fun j _ => abs_nonneg _) (mem_univ i)
  rw [h₂] at hi
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

theorem bind_const_of_entropy (μ : Law Ω) (K : Ω → Law A)
    (h : (μ.bind K).H ≤ μ.E (fun x => (K x).H)) {i : Ω} (hi : 0 < μ i) :
    K i = μ.bind K := by
  have hn (x : Ω) : 0 ≤ μ x * (K x).KL (μ.bind K) := by
    rcases (μ.nn x).eq_or_lt with hx|hx
    · rw [← hx,zero_mul]
    exact mul_nonneg hx.le (KL_nonneg (ac_bind μ K hx))
  have hg : μ i * (K i).KL (μ.bind K) ≤ μ.E (fun x => (K x).KL (μ.bind K)) :=
    single_le_sum (f := fun x => μ x * (K x).KL (μ.bind K)) (fun x _ => hn x) (mem_univ i)
  rw [H_bind_gap] at hg
  exact eq_of_KL (ac_bind μ K hi) (nonpos_of_mul_nonpos_right
    (hg.trans (sub_nonpos.mpr h)) hi)

theorem shift_eq {x y : Law G} (h : (x ⊛ y).H ≤ y.H)
    {i : G} (hi : 0 < x i) : y.shift i = x ⊛ y := by
  have he : x.bind y.shift = x ⊛ y := by
    apply ext_E
    intro f
    simp only [E_bind,E_shift,E_conv,add_comm]
  rw [← he]
  refine bind_const_of_entropy x y.shift ?_ hi
  have hs (j : G) : (y.shift j).H = y.H :=
    H_inj y (fun _ _ h' => add_right_cancel h')
  simp only [he,hs,E_const]
  exact h

/-- All translations preserving a law. -/
def periods (y : Law G) : AddSubgroup G where
  carrier := {g | ∀ z, y (z+g) = y z}
  zero_mem' := fun z => by simp
  add_mem' := fun {a b} ha hb z => by
    rw [← add_assoc,hb,ha]
  neg_mem' := fun {a} ha z => by
    simpa only [neg_add_cancel_right] using (ha (z+-a)).symm

theorem support_periods {x y : Law G} (h : (x ⊛ y).H ≤ y.H)
    {i j : G} (hi : 0 < x i) (hj : 0 < x j) : i-j ∈ periods y := by
  intro z
  have he := congrArg (fun q : Law G => q (z+i)) ((shift_eq h hj).trans (shift_eq h hi).symm)
  simpa only [shift_apply,add_sub_cancel_right,add_sub_assoc] using he

theorem mass_periods (y : Law G) (z : G) :
    (Nat.card (periods y) : ℝ) * y z ≤ 1 := by
  let e : periods y → G := fun i => z + i.val
  have inj : Function.Injective e := fun _ _ he => Subtype.ext (add_left_cancel he)
  have h : (∑ _i : periods y, y z) ≤ ∑ j, y j := by
    refine sum_le_sum_of_injOn e inj.injOn (fun _ _ => mem_univ _) ?_ ?_
    · exact fun i _ => (i.property z).symm.le
    · exact fun i _ _ => y.nn i
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,y.total] using h

theorem log_card_periods (y : Law G) : log (Nat.card (periods y) : ℝ) ≤ y.H := by
  rw [H,← E_neg]
  refine y.le_E_of_forall_le fun z hz => ?_
  have hp : 0 < (Nat.card (periods y) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := periods y)
  have h := log_le_log (mul_pos hp hz) (mass_periods y z)
  rw [log_mul hp.ne' hz.ne',log_one] at h
  linarith

end LogRank.Marton
