module
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! Every automorphism of the alternating group preserves three-cycles in degree at least seven. -/
@[expose] public section
noncomputable section
namespace LogRank.AltAut
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open Subgroup MulAction
open scoped Nat commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]

lemma three_factors (a : ℕ) :
    (a+3)! = (a+3)*(a+2)*(a+1)*a ! := by
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
  ring

lemma factorial_bound (k : ℕ) (hk : 3 ≤ k) : 2 * 3^k * k ! < 3 * (3*k-3)! := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hu : 3*(k+1) ≤ (3*k-3+3)*(3*k-3+2)*(3*k-3+1) := by
      calc
        _ = 1*3*(k+1) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [show 3*(k+1)-3 = 3*k-3+3 by omega,three_factors,pow_succ,Nat.factorial_succ k]
    calc
      _ = 2*3^k*k ! * (3*(k+1)) := by ring
      _ < 3*(3*k-3)! * (3*(k+1)) := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ ≤ _ := by
        have h := Nat.mul_le_mul_left (3*(3*k-3)!) hu
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

lemma many_cycles (n k : ℕ) (hn : 7 ≤ n) (hk : 2 ≤ k) (hkn : k*3 ≤ n) :
    2 * ((n - k*3)! * 3^k * k !) < (n - 3)! * 3 := by
  let r := n - k*3
  by_cases h : 3 ≤ k
  · have ha := Nat.mul_lt_mul_of_pos_left (factorial_bound k h) (Nat.factorial_pos r)
    have hb := Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add r (3*k-3))
    rw [show r + (3*k-3) = n-3 by unfold r; omega] at hb
    change 2*(r !*3^k*k !) < _
    calc
      _ = r ! * (2*3^k*k !) := by ring
      _ < r ! * (3*(3*k-3)!) := ha
      _ = r !*(3*k-3)!*3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  obtain rfl : k=2 := by omega
  have hr : 1 ≤ r := by unfold r; omega
  have hh : 4*3*2 ≤ (r+3)*(r+2)*(r+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  change 2*(r !*3^2*2!) < _
  rw [show n-3 = r+3 by unfold r; omega,three_factors]
  have hz := Nat.mul_le_mul_right (r !) hh
  have hp := Nat.factorial_pos r
  rw [show 2! = 2 by decide]
  linarith

lemma cent_bound [Nontrivial α] (e : MulAut (alternatingGroup α)) (x : alternatingGroup α) :
    Nat.card (centralizer {(x:Perm α)}) ≤ 2*Nat.card (centralizer {(e x:Perm α)}) := by
  let H := alternatingGroup α
  let K := centralizer {(x:Perm α)}
  let K' := centralizer {(e x:Perm α)}
  have hle : H.relIndex K ≤ 2 := by
    have hh := H.relIndex_dvd_index_of_normal K
    rw [show H.index = 2 from alternatingGroup.index_eq_two] at hh
    exact Nat.le_of_dvd (by decide) hh
  have hm : Nat.card (H ⊓ K : Subgroup (Perm α)) ≤ Nat.card K' := by
    let f : (H ⊓ K : Subgroup (Perm α)) → H := fun y => ⟨y.val,y.2.1⟩
    have hf (y) : (e (f y):Perm α) ∈ K' := by
      apply mem_centralizer_singleton_iff.mpr
      have h : Commute (f y) x :=
        (show f y*x = x*f y from Subtype.ext (mem_centralizer_singleton_iff.mp y.2.2).eq)
      exact (h.map e).map H.subtype
    refine Nat.card_le_card_of_injective (fun y => (⟨_,hf y⟩ : K')) ?_
    intro u v he
    have he' : (e (f u) : Perm α) = (e (f v) : Perm α) := congrArg (fun z : K' => z.val) he
    have hh : f u = f v := e.injective (Subtype.ext he')
    exact Subtype.ext (congrArg (fun z : H => z.val) hh)
  rw [← H.relIndex_mul_card K]
  exact Nat.mul_le_mul hle hm

theorem preserves_three (hn : 7 ≤ Fintype.card α) (e : MulAut (alternatingGroup α))
    {x : alternatingGroup α} (hx : (x : Perm α).IsThreeCycle) :
    (e x : Perm α).IsThreeCycle := by
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ho : orderOf (e x : Perm α) = 3 := by
    exact (orderOf_injective _ (alternatingGroup α).subtype_injective (e x)).trans
      ((e.orderOf_eq x).trans ((orderOf_injective _ (alternatingGroup α).subtype_injective x).symm.trans
        hx.orderOf))
  obtain ⟨j,hj⟩ := cycleType_prime_order (σ := (e x : Perm α)) (by rw [ho]; decide)
  rw [ho] at hj
  by_cases h : j=0
  · subst j
    exact hj
  have hs : (j+1)*3 ≤ Fintype.card α := by
    have ht := card_le_univ (e x : Perm α).support
    rwa [← sum_cycleType,hj,Multiset.sum_replicate,smul_eq_mul] at ht
  have hh := cent_bound e x
  rw [nat_card_centralizer,nat_card_centralizer,hx.cycleType,hj,Multiset.sum_replicate,
    smul_eq_mul,Multiset.prod_replicate,Multiset.toFinset_replicate,
    ite_eq_right (Nat.succ_ne_zero _),prod_singleton,Multiset.count_replicate_self] at hh
  simp only [Multiset.sum_singleton,Multiset.prod_singleton,Multiset.toFinset_singleton,
    prod_singleton,Multiset.count_singleton_self,Nat.factorial_one,mul_one] at hh
  exact False.elim ((many_cycles _ _ hn (by omega : 2 ≤ j+1) hs).not_ge hh)

end LogRank.AltAut
