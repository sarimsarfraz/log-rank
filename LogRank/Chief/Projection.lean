module
public import LogRank.Chief.Profile

/-!
# Simultaneous projections above a normal subgroup

The projections to local quotients need not jointly be faithful.
It is enough to recover a commutator modulo T from the corresponding
local quotient. This suffices because a nonabelian simple image is
perfect. No nilpotence or splitting assertion for the projections
is required.
-/

@[expose] public section
noncomputable section
namespace LogRank.Sections.Small
open Subgroup Chief
open scoped Classical commutatorElement

variable {G : Type} [Group G] {B : ℝ}

/-- T is the normal subgroup being factored out. For a block argument,
K i is the kernel of the action on block i, while f i takes values
in the quotient of the local action by the local stabilizer from T. -/
theorem cover_quotient (T : Subgroup G) [T.Normal]
    {I : Type} [Finite I] {Q : I → Type} [∀ i, Group (Q i)]
    (f : ∀ i, G →* Q i) (K : I → Subgroup G) (hn : ∀ i, (K i).Normal)
    (hi : ∀ x, (∀ i, x ∈ K i) → x = 1)
    (hc : ∀ i x, f i x = 1 → ∀ y : G, ∃ t ∈ T, ⁅x,y⁆ * t ∈ K i)
    (hs : ∀ i, Small (Q i) B) : Small (G ⧸ T) B := by
  intro R S _ _ hS q hq
  let π := QuotientGroup.mk' T
  let U := R.comap π
  let p : U →* S := q.comp (π.subgroupComap R)
  have hp : Function.Surjective p := hq.comp
    (π.subgroupComap_surjective R (QuotientGroup.mk'_surjective T))
  have ht : T ≤ U := by
    rw [← QuotientGroup.ker_mk' T]
    exact π.ker_le_comap R
  have ht' (x : U) (hx : x.val ∈ T) : p x = 1 := by
    change q _ = 1
    rw [show π.subgroupComap R x = 1 from Subtype.ext ((QuotientGroup.eq_one_iff _).mpr hx)]
    exact map_one _
  obtain ⟨i,he⟩ := Subdirect.one_misses hS hp (fun i => (K i).subgroupOf U)
    (fun i => (hn i).comap _) (fun x hx => Subtype.ext (hi x fun i => hx i))
  let L := ((f i).comp U.subtype).ker
  have hl := (inferInstance : L.Normal).map p hp
  rcases hl.eq_bot_or_eq_top with h|h
  · obtain ⟨g,hg⟩ := Subdirect.descend hp (f i) h
    exact hs i (U.map (f i)) S hS g hg
  have hk : ⁅L,L⁆ ≤ p.ker := by
    apply commutator_le.mpr
    intro x hx y _
    obtain ⟨t,htm,htk⟩ := hc i x hx y
    let u : U := ⟨t, ht htm⟩
    have h₀ := MonoidHom.mem_ker.mp
      ((Subgroup.map_eq_bot_iff _).mp he (show ⁅x,y⁆ * u ∈ (K i).subgroupOf U from htk))
    rw [map_mul,ht' u htm,mul_one] at h₀
    exact h₀
  have hb := (Subgroup.map_eq_bot_iff _).mpr hk
  rw [map_commutator,h,Subdirect.perfect hS] at hb
  exact (top_ne_bot hb).elim

end LogRank.Sections.Small
