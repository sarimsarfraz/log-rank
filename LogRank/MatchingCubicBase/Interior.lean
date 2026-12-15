module

public import LogRank.Matching.Move
public import LogRank.MatchingCubicBase.Spec

/-!
# The degree kernel is contained in the matching span
-/

@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E : Type}

namespace CubicBase

variable [Fintype E] {G : Network V E}

/-- Find a point for which every active test is tight on all matching vectors.
Use successive midpoints so no previously strict test becomes tight. -/
lemma witness (hp : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hc : Cubic G) (s : Finset (Test V E)) :
    ∃ x, Admissible G x ∧ ∀ i ∈ s, slack G x i = 0 →
      ∀ M, IsPerfect G M → slack G (vec M) i = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨M,hM,_⟩ := hc.2
    exact ⟨_, (hM 0).admissible, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,hs⟩ := ih
    by_cases hi : ∀ M, IsPerfect G M → slack G (vec M) i = 0
    · refine ⟨x,hx,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact fun _ => hi
      exact hs j hj
    push Not at hi
    obtain ⟨M,hM,hm⟩ := hi
    let y := (1/2:ℝ) • x + (1/2:ℝ) • vec M
    have hy : Admissible G y := (hp _).mpr (convex_convexHull ℝ _
      ((hp _).mp hx) ((hp _).mp hM.admissible) (by norm_num) (by norm_num) (by norm_num))
    have hs' (j : Test V E) : slack G y j = 0 →
        slack G x j = 0 ∧ slack G (vec M) j = 0 := by
      have he : slack G y j = (slack G x j + slack G (vec M) j) / 2 := by
        cases j with
        | inl e => simp only [y,slack,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
        | inr S =>
          simp only [y,slack,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
          ring
      intro hj
      have := hx.slack_nonneg j
      have := hM.admissible.slack_nonneg j
      constructor <;> linarith
    refine ⟨y,hy,?_⟩
    intro j hj hj'
    rcases mem_insert.mp hj with rfl|hj
    · exact (hm (hs' _ hj').2).elim
    exact hs j hj (hs' j hj').1

lemma singleton_cut (G : Network V E) (v : V) : cut G {v} = incident G v := by
  ext e
  rw [mem_cut,mem_incident]
  by_cases h : v ∈ G.ends e
  · simp [h]
  simp [inter_singleton_of_notMem h,h]

variable [Fintype V]

lemma compl_cut (G : Network V E) (S : Finset V) : cut G Sᶜ = cut G S := by
  ext e
  rw [mem_cut,mem_cut,← sdiff_eq_inter_compl]
  have h := card_sdiff_add_card_inter (G.ends e) S
  rw [G.two] at h
  omega

lemma sizes (hc : Cubic G) : Fintype.card V * 3 = Fintype.card E * 2 := by
  have h := incidence G univ univ
  simpa [hc.1,G.two] using h

/-- Every tight odd cut is incident to one vertex, possibly viewed from the
opposite side. -/
lemma tight (hc : Cubic G)
    (hn : ∀ S : Finset V, Odd S.card → 1 < S.card → 1 < Sᶜ.card →
      ∃ M, IsPerfect G M ∧ (M ∩ cut G S).card ≠ 1)
    (S : Finset V) (hs : Odd S.card)
    (ht : ∀ M, IsPerfect G M → slack G (vec M) (.inr ⟨S,hs⟩) = 0) :
    ∃ v, cut G S = incident G v := by
  have h := sizes hc
  have ho := Nat.odd_iff.mp hs
  have hb := card_le_univ S
  have he := card_compl S
  by_cases h₁ : 1 < S.card
  · by_cases h₂ : 1 < Sᶜ.card
    · obtain ⟨M,hM,hm⟩ := hn S hs h₁ h₂
      have hz := ht M hM
      rw [slack,vec_sum,sub_eq_zero] at hz
      exact (hm (by exact_mod_cast hz)).elim
    obtain ⟨v,hv⟩ := card_eq_one.mp (show Sᶜ.card = 1 by omega)
    exact ⟨v,by rw [← compl_cut,hv,singleton_cut]⟩
  obtain ⟨v,hv⟩ := card_eq_one.mp (show S.card = 1 by omega)
  exact ⟨v,by rw [hv,singleton_cut]⟩

omit [Fintype V] in
def degrees (G : Network V E) : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun z v := ∑ e ∈ incident G v, z e
  map_add' a b := by ext; simp [sum_add_distrib]
  map_smul' c a := by ext; simp [mul_sum]

/-- At the simultaneous witness, every zero-degree direction is viable.
One nonzero step suffices for membership in the linear span. -/
lemma kernel_lt (hp : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hc : Cubic G) (hv : 0 < Fintype.card V)
    (hn : ∀ S : Finset V, Odd S.card → 1 < S.card → 1 < Sᶜ.card →
      ∃ M, IsPerfect G M ∧ (M ∩ cut G S).card ≠ 1) :
    (degrees G).ker < Submodule.span ℝ (points G) := by
  obtain ⟨x,hx,hw⟩ := witness hp hc univ
  have hmem (y) (hy : Admissible G y) : y ∈ Submodule.span ℝ (points G) :=
    convexHull_min Submodule.subset_span (Submodule.convex _) ((hp y).mp hy)
  have hxp : x ∈ Submodule.span ℝ (points G) := hmem x hx
  constructor
  · intro z hz
    have hdeg (v : V) : ∑ e ∈ incident G v, z e = 0 :=
      congrFun (LinearMap.mem_ker.mp hz) v
    have htan : Tangent G x z := by
      refine ⟨hdeg,?_⟩
      rintro (e|⟨S,hs⟩) hi
      · obtain ⟨M,hM,hcover⟩ := hc.2
        obtain ⟨i,hi'⟩ := hcover e
        have he := hw _ (mem_univ _) hi _ (hM i)
        simp [slack,vec,hi'] at he
      obtain ⟨v,hv⟩ := tight hc hn S hs (hw _ (mem_univ _) hi)
      rw [changeAt,hv,hdeg]
    obtain ⟨t,ht,ht'⟩ := perturb hx htan
    have hd := (Submodule.span ℝ (points G)).sub_mem (hmem _ ht') hxp
    rw [add_sub_cancel_left] at hd
    exact ((Submodule.span ℝ (points G)).smul_mem_iff ht.ne').mp hd
  intro hincl
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hv
  have hzero : ∑ e ∈ incident G v, x e = 0 :=
    congrFun (LinearMap.mem_ker.mp (hincl hxp)) v
  exact one_ne_zero ((hx.degree v).symm.trans hzero)

lemma rank_lower (hp : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hc : Cubic G) (hv : 0 < Fintype.card V)
    (hn : ∀ S : Finset V, Odd S.card → 1 < S.card → 1 < Sᶜ.card →
      ∃ M, IsPerfect G M ∧ (M ∩ cut G S).card ≠ 1) :
    Fintype.card E + 1 ≤ finrank ℝ (degrees G).range + rank G := by
  have hr := (degrees G).finrank_range_add_finrank_ker
  rw [finrank_pi] at hr
  have hk := Submodule.finrank_lt_finrank_of_lt (kernel_lt hp hc hv hn)
  unfold rank
  omega

end CubicBase


end LogRank.Matching
