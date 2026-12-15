module

public import LogRank.Interaction.Transport.Test
public import LogRank.Interaction.Orbit.DualDetect

/-!
# Uniform agreement for all matched character pairs

A single subgroup M of the acting group is chosen independently of
both tested representations. A stable additive subgroup of the label
domain is chosen at the same time. Whenever the two restrictions to
M stay irreducible, any twists that produce a common type agree on
the additive subgroup.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction
open GroupEntropy Finset Clifford
open Real (log exp)
open scoped Classical

variable {G N A : Type} [Group G] [Fintype G] [AddCommGroup N] [Fintype N]
  {H : Subgroup G} [H.Normal] [Fintype A] (P : Table H A) (π : H →* Multiplicative N)
  (ρ : G →* AddMonoid.End N)

def Matched (M : Subgroup G) (m : ℝ) (x z : AddChar N ℂ) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : DecidableEq ι) (_ : DecidableEq κ)
    (_ : Nonempty ι) (_ : Nonempty κ) (U : URep G ι) (V : URep G κ),
    (Fintype.card ι : ℝ)^3 ≤ exp m ∧ (Fintype.card κ : ℝ)^3 ≤ exp m ∧
    (U.restrict M).Scalar ∧ (V.restrict M).Scalar ∧
    ∃ a ∈ types P U, ∃ b ∈ types P V, twist P π x a = twist P π z b

variable {X Z : Finset (AddChar N ℂ)} {m d R : ℝ}

theorem matching_detector (hπ : Function.Surjective π)
    (he : ∀ g h, (π (conjH H g h)).toAdd = ρ g (π h).toAdd)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ R)
    (hX : SingleOrbit (dualAction ρ) X) (hZ : SingleOrbit (dualAction ρ) Z)
    (hcard : (Z.card:ℝ) ≤ d)
    (hxord : ∀ x ∈ X, (addOrderOf x:ℝ) ≤ R)
    (hzord : ∀ z ∈ Z, (addOrderOf z:ℝ) ≤ R) :
    ∃ (M : Subgroup G) (D : AddSubgroup N), M.index ≤ X.card * Z.card ∧
      Stable ρ D ∧ log (D.index:ℝ) ≤ detectorBudget m d R ∧
      ∀ x ∈ X, ∀ z ∈ Z, Matched P π M m x z → ∀ n ∈ D, z n = x n := by
  obtain ⟨M,hM,hMX,hMZ⟩ := test_pair P ρ hX hZ
  obtain ⟨D,hs,hi,h⟩ := dual_detector ρ hm hd hr hX.trans hZ.trans hZ.inv hcard hxord hzord
  refine ⟨M,D,hM,hs,hi,?_⟩
  rintro x hx z hz ⟨ι,κ,_,_,_,_,_,_,U,V,hU,hV,hUM,hVM,a,ha,b,hb,ht⟩
  let := (types_nonempty P U).to_subtype
  let := (types_nonempty P V).to_subtype
  exact h _ hx _ hz (extension P π U) (extension P π V)
    (extension_info P π U hπ hU) (extension_info P π V hπ hV)
    ((system P π).witness (dualAction ρ) (action P) (types P U) (types P V)
      (act_twist P π ρ he) (mem_types_act P U) (mem_types_act P V)
      (hMX U hUM x hx) (hMZ U hUM z hz) (hMX V hVM x hx) (hMZ V hVM z hz) ha hb ht)

end LogRank.Interaction
