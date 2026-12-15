module
public import LogRank.AltIndex.Union

/-! Uniqueness and invariance of a large alternating subgroup. -/
@[expose] public section
noncomputable section
namespace LogRank.AltIndex
open AltProjective Sections Equiv Finset Subgroup Real
open scoped Classical Pointwise commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]

lemma index_preimage {G Q : Type} [Group G] [Group Q] [Finite G]
    (H : Subgroup G) (f : Q →* G) : (H.comap f).index ≤ H.index := by
  have h (x y : Q) : QuotientGroup.leftRel (H.comap f) x y ↔
      QuotientGroup.leftRel H (f x) (f y) := by
    simp only [QuotientGroup.leftRel_apply,mem_comap,map_mul,map_inv]
  rw [index_eq_card,index_eq_card]
  refine Nat.card_le_card_of_injective (Quotient.map' f fun x y => (h x y).mp) ?_
  simp_rw [← Quotient.eq''] at h
  refine Quotient.ind' fun x => ?_
  refine Quotient.ind' fun y => ?_
  exact (h x y).mpr

theorem large (H : Subgroup (alternatingGroup α))
    (hn : 100 * (1 + log (H.index:ℝ)) ≤ (Fintype.card α:ℝ)) :
    ∃ W : Finset α, (Wᶜ.card:ℝ) ≤ 20 * log H.index ∧ 5 ≤ W.card ∧ AA W ≤ H ∧
      ∀ g : alternatingGroup α, (∀ k ∈ H, g * k * g⁻¹ ∈ H) → g • W = W := by
  obtain ⟨S,hs,h⟩ := pack H
  have ht : 5 ≤ Sᶜ.card ∧ S.card + 3 ≤ Sᶜ.card := by
    have h₁ := card_add_card_compl S
    have h₂ : (S.card:ℝ) + 3 ≤ Sᶜ.card ∧ 5 ≤ (Sᶜ.card:ℝ) := by
      have h' : (S.card:ℝ) + Sᶜ.card = (Fintype.card α:ℝ) := by exact_mod_cast h₁
      constructor <;> linarith only [h',hn,hs,log_natCast_nonneg H.index]
    exact_mod_cast h₂.symm
  let F := univ.filter fun W : Finset α => AA W ≤ H
  have hF (W) : W ∈ F ↔ AA W ≤ H := by simp [F]
  have ha := (hF _).mpr (AA_generated ht.1 h)
  obtain ⟨W,hW,hm⟩ := F.exists_max_image card ⟨_,ha⟩
  have hw := (hF W).mp hW
  have hm' := hm _ ha
  refine ⟨W,(Nat.cast_le.mpr ?_).trans hs,ht.1.trans hm',hw,?_⟩
  · have := W.card_compl_add_card
    have := S.card_add_card_compl
    omega
  intro g hg
  have he : (g • W).card = W.card := card_smul_finset _ _
  have hi : 3 ≤ (W ∩ (g • W)).card := by
    have := card_union_add_card_inter W (g • W)
    have := card_le_univ (W ∪ (g • W))
    have := S.card_add_card_compl
    omega
  have huu := union_le hw (conj_le hw g hg) hi
  have hsub := left_eq_union.mp (eq_of_subset_of_card_le subset_union_left (hm _ ((hF _).mpr huu)))
  exact eq_of_subset_of_card_le hsub he.ge

end LogRank.AltIndex
