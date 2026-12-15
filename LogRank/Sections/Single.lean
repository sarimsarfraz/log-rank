module
public import LogRank.Sections.Types

/-!
# Detection in an isotypic restriction

If all the factors are visible in a representation and the restriction
to their product has just one type, they are all visible on that type.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open GroupEntropy Interaction.Clifford
open scoped Matrix ComplexOrder
variable {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {U : URep G ι} {V : URep G κ} [Fintype G] [Fintype A]
  {p : G →* Q} {s t : Finset (Subgroup Q)} {L : Subgroup Q}

lemma single_bound [Nonempty ι] (P : Table ((Joined s).comap p) A)
    (hp : Function.Surjective p) (hk : p.ker ≤ U.ker) (hc : Commutes s)
    (hper : ∀ L ∈ s, Component L) (ht : (types P U).card ≤ 1)
    (hv : ∀ L ∈ s, Visible p U L) :
    (s.card:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) := by
  obtain ⟨a,ha⟩ := types_nonempty P U
  have he : s ⊆ active P a := by
    intro L hl
    obtain ⟨b,hb,hh⟩ := visible_type P (hv L hl) hl
    have he := Finset.card_le_one.mp ht b hb a ha
    subst b
    exact mem_filter.mpr ⟨hl,hh⟩
  exact (Nat.cast_le.mpr (card_le_card he)).trans (active_bound P hp hk hc hper ha)

omit [Fintype G] in
lemma Component.ne_bot (hc : Component L) : L ≠ ⊥ := by
  intro he
  apply hc.nonabelian
  rw [he]
  infer_instance

omit [Fintype G] in
lemma Component.visible_id {L : Subgroup G} (hc : Component L) (hu : Function.Injective U.mat) :
    Visible (MonoidHom.id G) U L := by
  intro h
  apply hc.ne_bot
  refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (hu ?_)
  rw [map_one]
  exact (U.mem_ker _).mp (h hg)

theorem single_support [Nonempty ι] {s : Finset (Subgroup G)} (P : Table (Joined s) A)
    (hu : Function.Injective U.mat) (hc : Commutes s) (hp : ∀ L ∈ s, Component L)
    (ht : (types P U).card ≤ 1) :
    (s.card:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) := by
  have hk : (MonoidHom.id G).ker ≤ U.ker := by simp
  exact single_bound (s := s) (p := MonoidHom.id G) P Function.surjective_id hk hc hp ht
    (fun L hl => (hp L hl).visible_id hu)

end LogRank.Sections
