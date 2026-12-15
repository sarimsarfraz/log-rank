module
public import LogRank.Interaction.Transport.Stabilizers

/-! A single test for a whole pair of orbits. -/
@[expose] public section
noncomputable section
namespace LogRank.Interaction
open GroupEntropy Finset
open scoped Classical

variable {G V : Type} [Group G] [AddCommGroup V] (ρ : G →* AddMonoid.End V)

structure SingleOrbit (X : Finset V) : Prop where
  ne : X.Nonempty
  inv : ∀ g x, x ∈ X → ρ g x ∈ X
  trans : ∀ x ∈ X, ∀ y ∈ X, ∃ g, ρ g x = y

variable {G' : Type} [Group G'] {L : Subgroup G'}
  {ι : Type} [Fintype ι] [DecidableEq ι] {U : URep G' ι}

theorem scalar_mono {M : Subgroup G'} (h : (U.restrict L).Scalar) (hl : L ≤ M) :
    (U.restrict M).Scalar := by
  intro D hD
  rw [URep.mem_inter_iff] at hD
  exact h D fun g => hD ⟨g,hl g.property⟩

variable {N A : Type} [Fintype G] [AddCommGroup N]
  {H : Subgroup G} [H.Normal] [Fintype A] (P : Table H A)
  (η : G →* AddMonoid.End N)
  {Y W : Finset (AddChar N ℂ)}

open Clifford

def TestsOrbit (L : Subgroup G) (Y : Finset (AddChar N ℂ)) : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (U : URep G κ),
    (U.restrict L).Scalar →
    ∀ y ∈ Y, TransitiveAt (dualAction η) (action P) (types P U) y

theorem test_orbit (hY : SingleOrbit (dualAction η) Y) {y : AddChar N ℂ} (hy : y ∈ Y)
    {M : Subgroup G} (hM : M ≤ fixes (dualAction η) y) :
    TestsOrbit P η M Y := by
  intro κ _ _ W hW z hz
  obtain ⟨g,rfl⟩ := hY.trans y hy z hz
  exact TransitiveAt.translate _ _ (test_transitive P W η
    (fun k hk => hM hk : ∀ k ∈ M, dualAction η k y = y) hW) (mem_types_act P W) g

theorem test_pair (hY : SingleOrbit (dualAction η) Y) (hW : SingleOrbit (dualAction η) W) :
    ∃ M : Subgroup G, M.index ≤ Y.card * W.card ∧ TestsOrbit P η M Y ∧ TestsOrbit P η M W := by
  obtain ⟨y,hy⟩ := hY.ne
  obtain ⟨w,hw⟩ := hW.ne
  refine ⟨fixes (dualAction η) y ⊓ fixes (dualAction η) w,?_,
    test_orbit P η hY hy inf_le_left,test_orbit P η hW hw inf_le_right⟩
  exact Subgroup.index_inf_le.trans (Nat.mul_le_mul
    (fixes_index _ fun g => hY.inv g y hy) (fixes_index _ fun g => hW.inv g w hw))

end LogRank.Interaction
