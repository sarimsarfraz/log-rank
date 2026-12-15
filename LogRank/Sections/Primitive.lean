module
public import LogRank.Sections.Centralizer
public import LogRank.Interaction.Refine.General

/-!
# Primitive quotient bound from simple sections

In a faithful primitive action a minimal normal subgroup N is
transitive. Its centralizer is semiregular. In the nonabelian case
every component is detected on the coset of the stabilizer M.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open Interaction.Refine
variable {M N L : Subgroup G}

lemma central_trivial [N.Normal] (h : M ⊔ N = ⊤) (hf : M.normalCore = ⊥) :
    M ⊓ centralizer N = ⊥ := by
  rw [eq_bot_iff,← hf]
  intro g hg
  refine mem_core_of_test h hg.1 fun n hn => ?_
  rw [commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp hg.2 n hn)]
  exact M.one_mem

lemma outside [N.Normal] (h : M ⊔ N = ⊤) (hf : M.normalCore = ⊥)
    (hl : N ≤ normalizer L) (hn : L ≠ ⊥) : ¬ L ≤ M := by
  intro he
  apply hn
  rw [eq_bot_iff,← hf]
  intro g hg
  refine mem_core_of_test h (he hg) fun n hN => ?_
  exact he (le_normalizer_iff_commutator_le_right.mp hl (commutator_mem_commutator hN hg))

variable [Finite G]

lemma central_card [N.Normal] (h : M ⊔ N = ⊤) (hf : M.normalCore = ⊥) :
    Nat.card (centralizer (N : Set G)) ≤ M.index := by
  have he := M.relIndex_mul_card (centralizer N)
  rw [central_trivial h hf,Subgroup.card_bot,mul_one] at he
  rw [← he]
  exact rel_le_index _ _

lemma minimal_normal (hm : IsCoatom M) (hf : M.normalCore = ⊥) :
    ∃ N : Subgroup G, N.Normal ∧ M ⊔ N = ⊤ ∧
      (N ≤ centralizer N ∨ Layer N ∧ N ⊓ centralizer N = ⊥) := by
  let _ : Finite (Subgroup G) := Finite.of_injective
    (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let T : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊥}
  have ht : (⊤ : Subgroup G) ≠ ⊥ := fun he => hm.1 (top_unique (he ▸ bot_le))
  obtain ⟨N,⟨hn,hn'⟩,hmin⟩ := T.toFinite.exists_minimal
    (show T.Nonempty from ⟨⊤,inferInstance,ht⟩)
  let _ := hn
  have hnot : ¬ N ≤ M := fun he => hn' (eq_bot_iff.mpr
    ((normal_le_normalCore.mpr he).trans hf.le))
  have hs := hm.2 (M ⊔ N) (lt_of_le_not_ge le_sup_left (fun hu => hnot (le_sup_right.trans hu)))
  refine ⟨N,hn,hs,?_⟩
  by_cases h : N ≤ centralizer N
  · exact Or.inl h
  have hz (J : Subgroup G) (hj : J.Normal) (hl : J < N) : J = ⊥ :=
    Classical.byContradiction fun hh =>
      hl.not_ge (hmin (show J ∈ T from ⟨hj,hh⟩) hl.le)
  have hp : ⁅N,N⁆ = N := (derived_le N).eq_or_lt.resolve_right fun hlt =>
    h (commutator_eq_bot_iff_le_centralizer.mp (hz _ inferInstance hlt))
  exact Or.inr ⟨⟨hn,h,hp,fun J hj ht => (hz _ hj ht).le.trans bot_le⟩,
    hz _ inferInstance (lt_of_le_not_ge inf_le_left fun hh => h (hh.trans inf_le_right))⟩

lemma layer_bound [N.Normal] (hs : Small G B) (h : M ⊔ N = ⊤)
    (hf : M.normalCore = ⊥) (hn : Layer N) (hz : N ⊓ centralizer N = ⊥) :
    log (Nat.card N:ℝ) ≤ 4 * log (M.index:ℝ) * B := by
  obtain ⟨L,hl⟩ := hn.atom
  have hc := hl.commutes hn
  have hm : ∀ K ∈ orbit L, ¬ ⁅K,K⁆ ≤ M := by
    intro K hk
    have ha := hl.member hn hk
    rw [ha.perfect hn]
    exact outside h hf ha.norm (fun he => ha.noncentral (he ▸ bot_le))
  have ho : ∀ K ∈ orbit L, log (Nat.card K:ℝ) ≤ B := by
    intro K hk
    have ha := hl.member hn hk
    have hh := hn.center_bound ha
    rw [hz,Subgroup.card_bot] at hh
    have hb : log (Nat.card (center K):ℝ) ≤ 0 := by
      simpa using log_nat_mono Nat.card_pos hh
    simpa using (ha.component hn).size hs hb
  have hB : 0 ≤ B := (log_natCast_nonneg _).trans (ho _ (orbit_self L))
  rw [← hl.join hn]
  exact (hc.order ho).trans (mul_le_mul_of_nonneg_right (coset_bound hc hm) hB)

theorem primitive (hs : Small G B) (hb : 1 ≤ B) (hm : IsCoatom M) (hf : M.normalCore = ⊥) :
    log (Nat.card G:ℝ) ≤ log (M.index:ℝ) * (1 + 32*B^2*log (M.index:ℝ)) := by
  obtain ⟨N,hn,h,hcase⟩ := minimal_normal hm hf
  let _ := hn
  have hcent := log_nat_mono Nat.card_pos (central_card h hf)
  have ho : log (Nat.card N:ℝ) ≤ 4 * log (M.index:ℝ) * B := by
    rcases hcase with hc|⟨hl,hz⟩
    · refine (log_nat_mono Nat.card_pos (card_le_of_le hc)).trans (hcent.trans ?_)
      have hp := log_natCast_nonneg M.index
      linarith only [hp,mul_le_mul_of_nonneg_left hb hp]
    exact layer_bound hs h hf hl hz
  rw [log_order (centralizer (N : Set G))]
  exact (add_le_add hcent ((centralizer_bound_normal N).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg _) ho _) (by norm_num)))).trans_eq (by ring)

end LogRank.Sections
