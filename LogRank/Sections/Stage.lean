module
public import LogRank.Sections.Pair
public import LogRank.Sections.Budget
public import LogRank.ComponentTest.Branch

/-!
# One stage of the fixed-factor theorem

Test a large abelian section, a large orbit of commuting components,
or the whole kernel of the joint representation. Only the first two
tests can require a recursive call.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open GroupEntropy Interaction.Tensor
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype G] [Nonempty α] [Nonempty β] (a : URep G α) (b : URep G β)
  {R : ℕ} {t : ℝ}

theorem stage (hs : Small G t) (ht : 1 ≤ t) (hR : 1 ≤ R) (hr : log R ≤ t)
    (hd : log ((Fintype.card α + Fintype.card β : ℕ):ℝ) ≤ t)
    (hia : a.Scalar) (hib : b.Scalar) (hoa : OrderBound a R) (hob : OrderBound b R) :
    (∃ M : Subgroup G, log M.index ≤ 10^27*t^14 ∧ Certifies a b M t) ∨
      ∃ M : Subgroup G, log M.index ≤ 10^23*t^10 ∧ Branch a b M t R := by
  let d := Fintype.card α + Fintype.card β
  have ht0 := zero_le_one.trans ht
  have hd' : 1 ≤ d := (Fintype.card_pos (α := β)).trans_le (Nat.le_add_left _ _)
  let D := sectionLimit t d R
  have hD : 0 ≤ D := sectionLimit_nn t d R ht hd' hR
  have hD' : D ≤ 5*10^10*t^5 := level_bound ht hd' hR hd hr
  by_cases hl : LargeSection a b D
  · obtain ⟨M,hM,hh⟩ := large_step ht hR
      (Nat.le_add_left (Fintype.card β) (Fintype.card α)) hia hib hoa hob hl
    refine Or.inr ⟨M,(spend_index Fintype.card_pos Fintype.card_pos hd hM).trans ?_,hh⟩
    linarith only [ht,le_self_pow₀ ht (show 10 ≠ 0 by decide)]
  let p := quotient a b
  have hp : Function.Surjective p := surjective a b
  have hk : p.ker = a.ker ⊓ b.ker := ker_quotient a b
  let _ : Finite (Image a b) := Finite.of_surjective p hp
  have hq : Small (Image a b) t := hs.of_surjective p hp
  have ha : AbelianBound (Image a b) D := by
    intro N _ _
    exact le_of_not_gt fun h => hl (large_section a b N h)
  obtain ⟨C,s,hc,he⟩ := self_centralizing (Image a b)
  by_cases ho : ∀ L ∈ s, ((orbit L).card:ℝ) ≤ 4*t
  · left
    have hh := orbit_count (by positivity) hp hk hc.commute hc.components hc.stable hia hib ho
    have hm : (s.card:ℝ) ≤ 32*t^2 := hh.trans (by
      have h := mul_le_mul_of_nonneg_right hd ht0
      linarith only [h])
    have hc' := hc.order he hq ha (add_nonneg hD ht0) hm (model a b) (model_faithful a b)
    rw [Fintype.card_sum] at hc'
    refine ⟨a.ker ⊓ b.ker,?_,kernel_test inf_le_left inf_le_right⟩
    rw [image_size]
    exact hc'.trans (order_cost ht hd hD hD')
  right
  push Not at ho
  obtain ⟨L,hL,hn⟩ := ho
  have hl' := hc.bound hq ha hL
  have hu := orbit_subset hc.stable hL
  have hv := hc.commute.subset hu
  have hper : ∀ K ∈ orbit L, Component K := fun K h => hc.components K (hu h)
  have hw := total_count hp hk hv hper
  obtain ⟨_,⟨P⟩⟩ := table_exists ((Joined (orbit L)).comap p)
  have hty := many_types P hp hk hv hper
    ((mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)).trans_lt hn)
  refine ⟨ComponentTest.gate p L,?_,ComponentTest.branch p hp L hv hper a b P ht0
    (by linarith only [hn,ht0]) (kernel_pair hk).1 (kernel_pair hk).2 hia hib hoa hob hty⟩
  rw [ComponentTest.gate,index_comap_of_surjective _ hp]
  exact gate_cost ht hd hd' hD' hl' hw

end LogRank.Sections
