module

public import LogRank.MarkedPoly.Lower

/-!
# Counting decompositions of a marked monomial

Before pruning the pair list, each mark partition costs two single
record lists. Once the sum is specified, one short pair list and the
partition determine both records.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {A M Ω B Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype M] [Fintype Ω]
  [Fintype Δ] [Nonempty Δ]

namespace Scheme

variable (S : Scheme A M Ω B Δ) {D : ℕ} {L : ℝ}

def room (t : Tag M) := (S.ready ×ˢ S.ready).filter fun p => code p = t
def allowed (t : Tag M) := (S.room t).filter fun p => labels p ∈ S.book (level p)
def block (t : Tag M) (a : A) := (S.allowed t).filter fun p => level p = a

section
omit [Fintype Δ] [Nonempty Δ]

@[simp] theorem mem_block {t : Tag M} {a : A} {p : RecPair A M} :
    p ∈ S.block t a ↔
      p ∈ S.ready ×ˢ S.ready ∧ code p = t ∧ labels p ∈ S.book a ∧ level p = a := by
  simp only [block,allowed,room,mem_filter]
  constructor
  · rintro ⟨⟨⟨hp,ht⟩,h⟩,ha⟩
    exact ⟨hp,ht,ha ▸ h,ha⟩
  rintro ⟨hp,ht,h,ha⟩
  exact ⟨⟨⟨hp,ht⟩,ha.symm ▸ h⟩,ha⟩

omit [AddCommMonoid A] in
theorem retained_fiber (L : ℝ) (x : Ω) (a : A) :
    (∑ r with r.1 = a, S.retained L x r) ≤ exp L * S.μ a := by
  by_cases hh : (S.η x).push Prod.fst a ≤ exp L * S.μ a
  · refine le_trans ?_ hh
    rw [push_eq_prob,prob,sum_filter]
    refine sum_le_sum fun r _ => ?_
    by_cases hr : r.1 = a
    · rw [ite_eq_left hr,ite_eq_left hr]
      exact S.retained_le _ _ _
    rw [ite_eq_right hr,ite_eq_right hr]
  have hz : (∑ r with r.1 = a, S.retained L x r) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    simp only [retained,active,kept,mem_filter,(mem_filter.mp hr).2,hh,and_false,ite_false]
  rw [hz]
  exact mul_nonneg (exp_pos _).le (S.μ.nn _)

omit [AddCommMonoid A] in
theorem independent_fiber (L : ℝ) (x : Ω) (l : A × A) :
    (∑ p with labels p = l, S.independent L x p) ≤ exp (2*L) * S.μ.pair S.μ l := by
  have he : (univ.filter fun p : RecPair A M => labels p = l) =
      (univ.filter fun r => r.1 = l.1) ×ˢ (univ.filter fun r => r.1 = l.2) := by
    ext p
    simp [labels,Prod.ext_iff]
  rw [he,sum_product]
  simp only [independent,← mul_sum,← sum_mul]
  refine le_trans (mul_le_mul (S.retained_fiber L x l.1) (S.retained_fiber L x l.2)
    (sum_nonneg fun _ _ => S.retained_nn _ _ _)
    (mul_nonneg (exp_pos _).le (S.μ.nn _))) ?_
  rw [two_mul,exp_add,pair_apply,mul_mul_mul_comm]

omit [AddCommMonoid A] in
theorem room_pool {t : Tag M} {p : RecPair A M} (hp : p ∈ S.room t) :
    marks p ∈ Inventory.pool (S.ready.image Prod.snd) t := by
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  obtain ⟨hr,hs⟩ := mem_product.mp hp
  exact Inventory.mem_pool.mpr
    ⟨mem_product.mpr ⟨mem_image_of_mem _ hr,mem_image_of_mem _ hs⟩,ht⟩

end

variable {S} (h : S.Estimates D L)
include h

theorem pool_bound (t : Tag M) :
    ((Inventory.pool (S.ready.image Prod.snd) t).card : ℝ) ≤ exp (2*D) := by
  have hb : ∀ U ∈ S.ready.image Prod.snd, U.card ≤ D := by
    intro U hU
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hU
    exact h.degree r hr
  refine (Nat.cast_le.mpr (Inventory.pool_card hb t)).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) he (2*D)).trans_eq ?_
  rw [← exp_nat_mul]
  push_cast
  ring_nf

theorem room_card (t : Tag M) : ((S.room t).card : ℝ) ≤ exp (2*D + L/5) := by
  have hh : ((S.room t).card : ℝ) = ∑ e ∈ Inventory.pool (S.ready.image Prod.snd) t,
      (((S.room t).filter fun p => marks p = e).card:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_fiberwise_of_maps_to (g := marks) (fun _ hp => S.room_pool hp)
        (fun _ => (1:ℝ))).symm
  rw [hh,exp_add,show L/5=L/10+L/10 by ring,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pool_bound h t) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun e _ => ?_
  have hsub : ((S.room t).filter fun p => marks p = e) ⊆
      (S.ready.filter fun r => r.2 = e.1) ×ˢ (S.ready.filter fun r => r.2 = e.2) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hr,congrArg Prod.fst he⟩,
      mem_filter.mpr ⟨hs,congrArg Prod.snd he⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul (h.width _) (h.width _) (Nat.cast_nonneg _) (exp_pos _).le

theorem block_card (t : Tag M) (a : A) : ((S.block t a).card : ℝ) ≤ exp (3*D) := by
  have hc : (S.block t a).card ≤
      ((Inventory.pool (S.ready.image Prod.snd) t) ×ˢ S.book a).card := by
    refine card_le_card_of_injOn (fun p => (marks p,labels p)) ?_ ?_
    · intro p hp
      obtain ⟨hp,ht,hb,_⟩ := (S.mem_block).mp hp
      exact mem_product.mpr ⟨S.room_pool (mem_filter.mpr ⟨hp,ht⟩),hb⟩
    rintro ⟨⟨a,u⟩,⟨b,v⟩⟩ _ ⟨⟨c,w⟩,⟨d,z⟩⟩ _ he
    simp [labels,marks] at he
    exact Prod.ext (Prod.ext he.2.1 he.1.1) (Prod.ext he.2.2 he.1.2)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [card_product,Nat.cast_mul,show 3*(D:ℝ)=2*D+D by ring,exp_add]
  exact mul_le_mul (pool_bound h t) (h.short a) (Nat.cast_nonneg _) (exp_pos _).le

theorem omitted (x : Ω) :
    (∑ p, if labels p ∈ S.book (level p) then 0 else S.independent L x p) ≤ exp (-3*L) := by
  rw [show -3*L = 2*L + -5*L by ring,exp_add,← sum_fiberwise univ labels]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.miss (exp_pos _).le)
  rw [prob,mul_sum]
  refine sum_le_sum fun l _ => ?_
  by_cases hl : l ∈ S.book (total l)
  · simp only [hl,not_true_eq_false,ite_false,mul_zero]
    refine le_of_eq (sum_eq_zero fun p hp => ?_)
    rw [level,(mem_filter.mp hp).2,ite_eq_left hl]
  rw [ite_eq_left hl]
  refine le_trans ?_ (S.independent_fiber L x l)
  refine sum_le_sum fun p hp => ?_
  rw [level,(mem_filter.mp hp).2,ite_eq_right hl]

end Scheme

end LogRank.MarkedPoly
