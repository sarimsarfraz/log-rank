module

public import LogRank.Interaction.Tensor.Budget
public import LogRank.Interaction.Tensor.Decoder
public import LogRank.Interaction.Refine

/-!
# Fixed-factor cancellation in arbitrary finite solvable groups

The same one subgroup works for all tested representations up to
the stated size. The first cost bound uses an arbitrary subgroup,
and the second chooses a subnormal test. Both bounds are explicit.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)
open Solvable Real

variable [Fintype G] [Group.IsSolvable G] [Nonempty α] [Nonempty β] {R : ℕ} {t : ℝ}

theorem test_core (ht : 1 ≤ t) (hR : 1 ≤ R) (hr : log R ≤ t)
    (hd : log ((Fintype.card α + Fintype.card β : ℕ):ℝ) ≤ t)
    (hia : a.Scalar) (hib : b.Scalar) (hoa : OrderBound a R) (hob : OrderBound b R) :
    ∃ M : Subgroup G, log M.index ≤ partialCost t (Fintype.card α) ∧ Certifies a b M t := by
  induction hn : Fintype.card α using Nat.strong_induction_on generalizing G α β with
  | ind n ih =>
    subst n
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    let D := Fintype.card α + Fintype.card β
    have hD : 1 ≤ D := (Fintype.card_pos (α := β)).trans_le (Nat.le_add_left _ _)
    rcases image_or_section a b (sectionLimit t D R) with hsmall|hlarge
    · refine ⟨a.ker ⊓ b.ker,hsmall.trans ?_,kernel_test inf_le_left inf_le_right⟩
      exact (small_order ht hD hR hd hr).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (log_natCast_nonneg _)))
    obtain ⟨M,hM,hM'⟩ := large_step ht hR (Nat.le_add_left (Fintype.card β) (Fintype.card α))
      hia hib hoa hob hlarge

    rcases hM' with hc|⟨J,i,j,c,d,hJ,hi,hj,hc,hd',hic,hid,hoc,hod,hpass⟩
    · refine ⟨M,?_,hc⟩
      refine (spend_index Fintype.card_pos Fintype.card_pos hd hM).trans ?_
      have hle : t ≤ t^12 := le_self_pow₀ ht (by decide)
      unfold partialCost
      linarith only [hle,ht0,mul_nonneg ht0 (log_natCast_nonneg (Fintype.card α))]
    have hi' : i < Fintype.card α :=
      (lt_mul_of_one_lt_left hi hJ).trans_eq hc
    have hj' : j < Fintype.card β :=
      (lt_mul_of_one_lt_left hj hJ).trans_eq hd'
    have h' : log ((Fintype.card (Fin i) + Fintype.card (Fin j):ℕ):ℝ) ≤ t := by
      rw [Fintype.card_fin,Fintype.card_fin]
      exact (log_mono_nat (by omega) (Nat.add_le_add hi'.le hj'.le)).trans hd
    let : Nonempty (Fin i) := ⟨⟨0,hi⟩⟩
    let : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
    obtain ⟨K,hK,hK'⟩ := ih i hi' c d h' hic hid hoc hod (Fintype.card_fin i)
    exact ⟨M ⊓ K.map J.subtype,spend_all ht Fintype.card_pos Fintype.card_pos hd hM
      hJ hi hc hK,hpass.lift ht0 hK'⟩

theorem fixed_test (ht : 1 ≤ t) (hR : 1 ≤ R) (hr : log R ≤ t)
    (hd : log ((Fintype.card α + Fintype.card β : ℕ):ℝ) ≤ t)
    (hia : a.Scalar) (hib : b.Scalar) (hoa : OrderBound a R) (hob : OrderBound b R) :
    ∃ M : Subgroup G, log M.index ≤ 2*10^24*t^12 ∧ Certifies a b M t := by
  obtain ⟨M,hM,h⟩ := test_core a b ht hR hr hd hia hib hoa hob
  exact ⟨M,hM.trans (partialCost_le ht (index_cost Fintype.card_pos Fintype.card_pos hd).1),h⟩

theorem fixed_subnormal (ht : 1 ≤ t) (hR : 1 ≤ R) (hr : log R ≤ t)
    (hd : log ((Fintype.card α + Fintype.card β : ℕ):ℝ) ≤ t)
    (hia : a.Scalar) (hib : b.Scalar) (hoa : OrderBound a R) (hob : OrderBound b R) :
    ∃ M : Subgroup G, M.IsSubnormal ∧ log M.index ≤ 10^50*t^24 ∧ Certifies a b M t := by
  obtain ⟨M,hM,h⟩ := fixed_test a b ht hR hr hd hia hib hoa hob
  obtain ⟨K,hK,hs,hl⟩ := subnormal_refinement_le M hM
  refine ⟨K,hs,hl.trans ?_,h.down hK⟩
  linarith only [pow_le_pow_right₀ ht (show 12 ≤ 24 by decide),show 0 ≤ t^24 by positivity]

end LogRank.Interaction.Tensor
