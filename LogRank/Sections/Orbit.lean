module
public import LogRank.Sections.Cosets

/-! Conjugate families of subgroups in a finite group. -/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

variable {L A N : Subgroup G} {s : Finset (Subgroup G)}

def turn (g : G) (L : Subgroup G) := L.map (MulAut.conj g).toMonoidHom

@[simp] lemma turn_one (L : Subgroup G) : turn 1 L = L := by
  unfold turn
  rw [map_one]
  exact Subgroup.map_id _

lemma turn_mul (g h : G) (L : Subgroup G) :
    turn (g*h) L = turn g (turn h L) := by
  unfold turn
  rw [Subgroup.map_map,map_mul]
  rfl

lemma turn_le (g : G) : turn g L ≤ turn g A ↔ L ≤ A :=
  map_le_map_iff_of_injective (MulAut.conj g).injective

lemma turn_injective (g : G) : Function.Injective (turn g) :=
  map_injective (MulAut.conj g).injective

lemma turn_card (g : G) (L : Subgroup G) : Nat.card (turn g L) = Nat.card L :=
  Nat.card_congr ((MulAut.conj g).subgroupMap L).symm.toEquiv

lemma turn_derived (g : G) (L A : Subgroup G) :
    turn g ⁅L,A⁆ = ⁅turn g L,turn g A⁆ :=
  map_commutator _ _ _

lemma turn_normal (g : G) (N : Subgroup G) [N.Normal] : turn g N = N :=
  Normal.map_conj_eq N g

lemma turn_le_normal (g : G) [N.Normal] : turn g L ≤ N ↔ L ≤ N := by
  simpa only [turn_normal g N] using (turn_le (L := L) (A := N) g)

lemma turn_normalizes (g : G) [N.Normal] :
    N ≤ normalizer (turn g L : Set G) ↔ N ≤ normalizer L := by
  rw [le_normalizer_iff_commutator_le_right,le_normalizer_iff_commutator_le_right]
  simpa only [turn_derived,turn_normal g N] using (turn_le (L := ⁅N,L⁆) (A := L) g)

lemma turn_bot (g : G) : turn g ⊥ = ⊥ := Subgroup.map_bot _

lemma turn_commutes (g : G) :
    turn g L ≤ centralizer (turn g A : Set G) ↔ L ≤ centralizer A := by
  rw [← commutator_eq_bot_iff_le_centralizer,← commutator_eq_bot_iff_le_centralizer,
    ← turn_derived]
  simpa only [turn_bot] using (turn_injective g).eq_iff (a := ⁅L,A⁆) (b := ⊥)

def Stable (s : Finset (Subgroup G)) : Prop := ∀ L ∈ s, ∀ g : G, turn g L ∈ s

lemma Stable.normal (hs : Stable s) : (Joined s).Normal := by
  refine ⟨fun x hx g => ?_⟩
  have h : Joined s ≤ turn g⁻¹ (Joined s) := by
    refine joined_le fun L hL => ?_
    rw [← turn_le g,← turn_mul,mul_inv_cancel,turn_one]
    exact le_joined (hs L hL g)
  have ht : turn g (Joined s) ≤ Joined s := by
    simpa only [← turn_mul,mul_inv_cancel,turn_one] using (turn_le g).mpr h
  exact ht (show g*x*g⁻¹ ∈ turn g (Joined s) from ⟨x,hx,rfl⟩)

lemma Stable.union {t : Finset (Subgroup G)} (h : Stable s) (ht : Stable t) : Stable (s ∪ t) :=
  fun L hL g => mem_union.mpr ((mem_union.mp hL).imp (fun hl => h L hl g) (fun hl => ht L hl g))

variable [Finite G]

def orbit (L : Subgroup G) : Finset (Subgroup G) :=
  (Set.range (fun g : G => turn g L)).toFinite.toFinset

lemma mem_orbit : A ∈ orbit L ↔ ∃ g, turn g L = A := Set.Finite.mem_toFinset _

lemma orbit_self (L : Subgroup G) : L ∈ orbit L := mem_orbit.mpr ⟨1,turn_one _⟩

lemma orbit_stable (L : Subgroup G) : Stable (orbit L) := by
  intro A h g
  obtain ⟨k,rfl⟩ := mem_orbit.mp h
  exact mem_orbit.mpr ⟨g*k,turn_mul _ _ _⟩

lemma orbit_subset (hs : Stable s) (hL : L ∈ s) : orbit L ⊆ s := by
  intro A h
  obtain ⟨g,rfl⟩ := mem_orbit.mp h
  exact hs L hL g

lemma orbit_eq (h : A ∈ orbit L) : orbit A = orbit L := by
  refine Subset.antisymm (orbit_subset (orbit_stable _) h)
    (orbit_subset (orbit_stable _) ?_)
  obtain ⟨g,rfl⟩ := mem_orbit.mp h
  exact mem_orbit.mpr ⟨g⁻¹,by rw [← turn_mul,inv_mul_cancel,turn_one]⟩

lemma orbit_normal (L : Subgroup G) : (Joined (orbit L)).Normal :=
  (orbit_stable L).normal

lemma orbit_le [N.Normal] (hle : L ≤ N) : Joined (orbit L) ≤ N := by
  refine joined_le fun A h => ?_
  obtain ⟨g,rfl⟩ := mem_orbit.mp h
  exact (turn_le_normal g).mpr hle

end LogRank.Sections
