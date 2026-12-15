module
public import LogRank.Sections.Orbit
public import Mathlib.Order.Preorder.Finite
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Splitting a minimal noncentral normal section

Choose an H-normal subgroup minimal among those outside the center
of H. Its translates generate H and commute pairwise modulo the center.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

variable {L K A N Z : Subgroup G} {s : Finset (Subgroup G)}

/-- A perfect normal subgroup minimal outside its own center. -/
structure Layer (N : Subgroup G) : Prop where
  normal : N.Normal
  noncentral : ¬ N ≤ centralizer N
  perfect : ⁅N,N⁆ = N
  minimal : ∀ J : Subgroup G, J.Normal → J < N → J ≤ centralizer N

/-- A minimal noncentral subgroup normalized by N. -/
structure Atom (N L : Subgroup G) : Prop where
  le : L ≤ N
  norm : N ≤ normalizer L
  noncentral : ¬ L ≤ centralizer N
  minimal : ∀ J : Subgroup G, N ≤ normalizer J → J < L → J ≤ centralizer N

lemma norm_inf (h : N ≤ normalizer L) (h' : N ≤ normalizer K) :
    N ≤ normalizer (L ⊓ K : Subgroup G) :=
  le_normalizer_iff.mpr fun g hg x hx =>
    ⟨le_normalizer_iff.mp h g hg x hx.1,le_normalizer_iff.mp h' g hg x hx.2⟩

lemma norm_derived (h : N ≤ normalizer L) : N ≤ normalizer (⁅L,L⁆ : Subgroup G) := by
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq,map_commutator,
    mem_normalizer_iff_map_conj_eq.mp (h hg)]

lemma derived_le (L : Subgroup G) : ⁅L,L⁆ ≤ L :=
  le_normalizer_iff_commutator_le_right.mp le_normalizer

lemma central_mod [Z.Normal] (s : Finset (Subgroup G)) (h : ∀ A ∈ s, ⁅A,L⁆ ≤ Z) :
    ⁅Joined s,L⁆ ≤ Z := by
  let π := QuotientGroup.mk' Z
  have hh (K : Subgroup G) : ⁅K,L⁆ ≤ Z ↔ K ≤ (centralizer (L.map π : Set (G ⧸ Z))).comap π := by
    rw [← map_le_iff_le_comap,← commutator_eq_bot_iff_le_centralizer,← map_commutator,
      Subgroup.map_eq_bot_iff]
    simp [π]
  exact (hh _).mpr (joined_le fun K hk => (hh _).mp (h K hk))

lemma central_of_perfect (h : ⁅N,N⁆ = N) (hc : ⁅N,L⁆ ≤ centralizer N) :
    N ≤ centralizer L := by
  have h₁ := commutator_eq_bot_iff_le_centralizer.mpr hc
  have h₂ : ⁅⁅L,N⁆,N⁆ = ⊥ := by rw [commutator_comm L N,h₁]
  have h₃ := commutator_commutator_eq_bot_of_rotate h₁ h₂
  rw [h] at h₃
  exact commutator_eq_bot_iff_le_centralizer.mp h₃

lemma Atom.cross (h : Atom N L) (k : Atom N K) (hne : L ≠ K) :
    ⁅L,K⁆ ≤ centralizer N := by
  have hu : L ⊓ K < L := by
    refine lt_of_le_not_ge inf_le_left fun hh => ?_
    have hl : L ≤ K := hh.trans inf_le_right
    exact h.noncentral (k.minimal _ h.norm (lt_of_le_of_ne hl hne))
  exact (le_inf (le_normalizer_iff_commutator_le_left.mp (k.le.trans h.norm))
    (le_normalizer_iff_commutator_le_right.mp (h.le.trans k.norm))).trans
      (h.minimal _ (norm_inf h.norm k.norm) hu)

lemma Atom.conjugate [N.Normal] (h : Atom N L) (g : G) : Atom N (turn g L) := by
  refine ⟨(turn_le_normal g).mpr h.le,(turn_normalizes g).mpr h.norm,
    fun he => h.noncentral ((turn_le_normal g).mp he),?_⟩
  intro J hj ht
  refine (turn_le_normal g⁻¹).mp (h.minimal _ ((turn_normalizes g⁻¹).mpr hj) ?_)
  refine lt_of_le_not_ge ?_ ?_
  · simpa only [← turn_mul,inv_mul_cancel,turn_one] using (turn_le g⁻¹).mpr ht.le
  intro hh
  apply ht.not_ge
  simpa only [← turn_mul,mul_inv_cancel,turn_one] using (turn_le g).mpr hh

variable [Finite G]

lemma Layer.atom (hn : Layer N) : ∃ L, Atom N L := by
  let _ : Finite (Subgroup G) := Finite.of_injective
    (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let T : Set (Subgroup G) := {L | L ≤ N ∧ N ≤ normalizer L ∧ ¬ L ≤ centralizer N}
  obtain ⟨L,⟨hl,hc,h⟩,hm⟩ := T.toFinite.exists_minimal
    (show T.Nonempty from ⟨N,le_rfl,le_normalizer,hn.noncentral⟩)
  refine ⟨L,hl,hc,h,fun J hj ht => ?_⟩
  exact Classical.byContradiction fun he =>
    ht.not_ge (hm (show J ∈ T from ⟨ht.le.trans hl,hj,he⟩) ht.le)

lemma Atom.member (h : Atom N L) (hn : Layer N) (hk : K ∈ orbit L) : Atom N K := by
  let _ := hn.normal
  obtain ⟨g,rfl⟩ := mem_orbit.mp hk
  exact h.conjugate g

lemma Atom.join (h : Atom N L) (hn : Layer N) : Joined (orbit L) = N := by
  let _ := hn.normal
  refine (orbit_le h.le).eq_or_lt.resolve_right fun ht =>
    h.noncentral ((le_joined (orbit_self L)).trans (hn.minimal _ (orbit_normal L) ht))

lemma Atom.perfect (h : Atom N L) (hn : Layer N) : ⁅L,L⁆ = L := by
  let _ := hn.normal
  refine (derived_le L).eq_or_lt.resolve_right fun ht => ?_
  have hc : ⁅N,L⁆ ≤ centralizer N := by
    conv_lhs => lhs; rw [← h.join hn]
    apply central_mod
    intro K hk
    by_cases he : K = L
    · subst K
      exact h.minimal _ (norm_derived h.norm) ht
    exact (h.member hn hk).cross h he
  exact h.noncentral (le_centralizer_iff.mp (central_of_perfect hn.perfect hc))

lemma Atom.commutes (h : Atom N L) (hn : Layer N) : Commutes (orbit L) := by
  intro K hk A ha he
  have kk := h.member hn hk
  have aa := h.member hn ha
  exact central_of_perfect (kk.perfect hn) ((kk.cross aa he).trans (centralizer_le kk.le))

end LogRank.Sections
