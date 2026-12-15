module
public import LogRank.Sections.Stage
public import LogRank.Sections.Refine
public import LogRank.Interaction.Tensor.Pure

/-!
# Fixed factors with bounded nonabelian simple sections

Each recursion descends to a strictly smaller positive dimension.
The cost of intersecting with the returned subgroup includes the
index of the inertia group.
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

theorem test_core (hs : Small G t) (ht : 1 ≤ t) (hR : 1 ≤ R) (hr : log R ≤ t)
    (hd : log ((Fintype.card α + Fintype.card β : ℕ):ℝ) ≤ t)
    (hia : a.Scalar) (hib : b.Scalar) (hoa : OrderBound a R) (hob : OrderBound b R) :
    ∃ M : Subgroup G, log M.index ≤ budget t (Fintype.card α) ∧ Certifies a b M t := by
  induction hn : Fintype.card α using Nat.strong_induction_on generalizing G α β with
  | ind n ih =>
    subst n
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hb : 10^27*t^14 ≤ budget t (Fintype.card α) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (log_natCast_nonneg _))
    rcases stage a b hs ht hR hr hd hia hib hoa hob with ⟨M,hM,h⟩|⟨M,hM,h⟩
    · exact ⟨M,hM.trans hb,h⟩
    rcases h with hc|⟨J,i,j,c,d,hJ,hi,hj,hc,hd',hic,hid,hoc,hod,hpass⟩
    · refine ⟨M,hM.trans (le_trans ?_ hb),hc⟩
      linarith only [pow_le_pow_right₀ ht (show 10 ≤ 14 by decide),show 0 ≤ t^14 by positivity]
    have hi' : i < Fintype.card α := (lt_mul_of_one_lt_left hi hJ).trans_eq hc
    have hj' : j < Fintype.card β := (lt_mul_of_one_lt_left hj hJ).trans_eq hd'
    have h' : log ((Fintype.card (Fin i) + Fintype.card (Fin j):ℕ):ℝ) ≤ t := by
      rw [Fintype.card_fin,Fintype.card_fin]
      exact (log_nat_mono (by omega) (Nat.add_le_add hi'.le hj'.le)).trans hd
    let _ : Nonempty (Fin i) := ⟨⟨0,hi⟩⟩
    let _ : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
    obtain ⟨K,hK,hK'⟩ := ih i hi' c d (hs.subgroup J) h' hic hid hoc hod (Fintype.card_fin i)
    refine ⟨M ⊓ K.map J.subtype,?_,hpass.lift ht0 hK'⟩
    have hjc : log J.index ≤ t := (log_nat_mono index_pos
      ((Nat.le_mul_of_pos_right J.index hi).trans_eq hc)).trans
        (index_cost Fintype.card_pos Fintype.card_pos hd).1
    exact (log_inf_map M J K).trans ((add_le_add hM (add_le_add hK hjc)).trans
      (next_budget ht hJ hi hc))

theorem fixed_test (hs : Small G t) (ht : 1 ≤ t) (hR : 1 ≤ R) (hr : log R ≤ t)
    (hd : log ((Fintype.card α + Fintype.card β : ℕ):ℝ) ≤ t)
    (hia : a.Scalar) (hib : b.Scalar) (hoa : OrderBound a R) (hob : OrderBound b R) :
    ∃ M : Subgroup G, log M.index ≤ 2*10^27*t^14 ∧ Certifies a b M t := by
  obtain ⟨M,hM,h⟩ := test_core a b hs ht hR hr hd hia hib hoa hob
  exact ⟨M,hM.trans (budget_le ht (index_cost Fintype.card_pos Fintype.card_pos hd).1),h⟩

theorem fixed_subnormal (hs : Small G t) (ht : 1 ≤ t) (hR : 1 ≤ R) (hr : log R ≤ t)
    (hd : log ((Fintype.card α + Fintype.card β : ℕ):ℝ) ≤ t)
    (hia : a.Scalar) (hib : b.Scalar) (hoa : OrderBound a R) (hob : OrderBound b R) :
    ∃ M : Subgroup G, M.IsSubnormal ∧ log M.index ≤ 10^57*t^30 ∧ Certifies a b M t := by
  obtain ⟨M,hM,h⟩ := fixed_test a b hs ht hR hr hd hia hib hoa hob
  obtain ⟨K,hK,hs',hl⟩ := refinement_le hs ht M hM
  refine ⟨K,hs',hl.trans ?_,h.down hK⟩
  linarith only [pow_le_pow_right₀ ht (show 14 ≤ 30 by decide),show 0 ≤ t^30 by positivity]

end LogRank.Sections
