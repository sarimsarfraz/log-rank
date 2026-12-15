module
public import LogRank.Sections.Atom
public import LogRank.Sections.Basic

/-! The factors found in a layer are perfect and simple modulo their centers. -/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

variable {L K A N : Subgroup G}

structure Component (L : Subgroup G) : Prop where
  nonabelian : ¬ IsMulCommutative L
  perfect : ⁅L,L⁆ = L
  minimal : ∀ K : Subgroup G, L ≤ normalizer K → K < L → K ≤ centralizer L

theorem Atom.component [Finite G] (h : Atom N L) (hn : Layer N) : Component L := by
  have hp := h.perfect hn
  refine ⟨fun hh => ?_,hp,?_⟩
  · have ht := commutator_self_eq_bot_iff.mpr hh
    rw [hp] at ht
    exact h.noncentral (ht ▸ bot_le)
  intro K hK ht
  have hh : N ≤ normalizer K := by
    rw [← h.join hn]
    refine joined_le fun J hJ => ?_
    by_cases he : J = L
    · exact he ▸ hK
    exact ((h.commutes hn J hJ L (orbit_self _) he).trans (centralizer_le ht.le)).trans
      (centralizer_le_normalizer (K : Set G))
  exact (h.minimal K hh ht).trans (centralizer_le h.le)

lemma norm_map (J : Subgroup L) [J.Normal] : L ≤ normalizer (J.map L.subtype : Set G) := by
  rw [le_normalizer_iff]
  rintro g hg _ ⟨x,hx,rfl⟩
  exact ⟨_,Normal.conj_mem x hx (⟨g,hg⟩ : L),rfl⟩

lemma Component.proper (h : Component L) (J : Subgroup L) [J.Normal] (hj : J ≠ ⊤) :
    J ≤ center L := by
  have ht : J.map L.subtype < L := by
    have he := (map_lt_map_iff_of_injective L.subtype_injective).mpr (lt_top_iff_ne_top.mpr hj)
    simpa only [Subgroup.map_top,range_subtype] using he
  have hc := h.minimal _ (norm_map J) ht
  intro x hx
  refine mem_center_iff.mpr fun y => Subtype.ext ?_
  exact mem_centralizer_iff.mp (hc (show (x : G) ∈ J.map L.subtype from ⟨x,hx,rfl⟩)) y y.2

lemma Component.simple (h : Component L) : IsSimpleGroup (L ⧸ center L) := by
  have hc : center L ≠ ⊤ := fun he => h.nonabelian (center_eq_top_iff.mp he)
  let _ := QuotientGroup.nontrivial_iff.mpr hc
  let π := QuotientGroup.mk' (center L)
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  refine ⟨fun J hJ => ?_⟩
  by_cases hj : J.comap π = ⊤
  · exact Or.inr (Subgroup.comap_injective hs (hj.trans (comap_top π).symm))
  left
  have hl := h.proper (J.comap π) hj
  have hb : J.comap π ≤ (⊥ : Subgroup _).comap π := by simpa [π] using hl
  exact eq_bot_iff.mpr ((comap_le_comap_of_surjective hs).mp hb)

lemma Component.perfect_top (h : Component L) : ⁅(⊤ : Subgroup L),(⊤ : Subgroup L)⁆ = (⊤ : Subgroup L) := by
  apply Subgroup.map_injective L.subtype_injective
  rw [map_commutator,Subgroup.map_top,range_subtype,h.perfect]

lemma Component.factor_nonabelian (h : Component L) :
    ¬ IsMulCommutative (L ⧸ center L) := by
  let π := QuotientGroup.mk' (center L)
  intro ha
  have hp := congrArg (Subgroup.map π) h.perfect_top
  rw [map_commutator,map_top_of_surjective π (QuotientGroup.mk'_surjective _),
    commutator_self_eq_bot_iff.mpr (by infer_instance)] at hp
  let _ := h.simple
  exact bot_ne_top hp

lemma Component.factor_size (h : Component L) (hs : Small G B) :
    log ((center L).index:ℝ) ≤ B := by
  let _ := h.simple
  rw [index_eq_card]
  exact hs L _ h.factor_nonabelian (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

end LogRank.Sections
