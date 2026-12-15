module

public import LogRank.Interaction.Transport.Witness
public import LogRank.Interaction.Clifford

/-!
# A transport witness for two restricted representations

The only randomness is a uniform group element and a uniform
extension of a twisting label. The orbit action on all types of H
need not be transitive.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open Entropy Entropy.Law GroupEntropy Finset
open Real (log exp)
open scoped Classical

variable {G N A ι κ : Type} [Group G] [Fintype G] [AddCommGroup N] [Fintype N]
  {H : Subgroup G} [H.Normal] [Fintype A] (P : Table H A) (π : H →* Multiplicative N)
  [Fintype ι] [DecidableEq ι] [Nonempty ι] (U : URep G ι)
  [Fintype κ] [DecidableEq κ] [Nonempty κ] (V : URep G κ)

def system : Twists (AddChar N ℂ) A :=
  ⟨twist P π,twist_zero P π,twist_add P π⟩

def extension : Law (AddChar N ℂ) :=
  let := (types_nonempty P U).to_subtype
  (system P π).mixture (types P U)

omit [H.Normal] in
theorem extension_info (hπ : Function.Surjective π) {m : ℝ}
    (hm : (Fintype.card ι : ℝ)^3 ≤ exp m) :
    ∀ χ, 0 < extension P π U χ → -log (extension P π U χ) ≤ m := by
  let := (types_nonempty P U).to_subtype
  refine (system P π).mix_info (types P U) fun a ha => le_trans ?_ hm
  have h : ((system P π).fiber a).card ≤ (Fintype.card ι)^2 :=
    (twist_fiber_le P π hπ a ((system P π).mark a)).trans
      (Nat.pow_le_pow_left (type_dim_le P U ha) _)
  rw [pow_succ',← Nat.cast_pow]
  exact mul_le_mul (Nat.cast_le.mpr (types_card P U)) (Nat.cast_le.mpr h)
    (by positivity) (by positivity)

variable (ρ : G →* AddMonoid.End N)

omit [Nonempty ι] [Fintype N] in
lemma test_transitive {L : Subgroup G} {x : AddChar N ℂ}
    (hl : ∀ g ∈ L, dualAction ρ g x = x) (hs : (U.restrict L).Scalar) :
    TransitiveAt (dualAction ρ) (action P) (types P U) x := by
  intro a ha b hb
  obtain ⟨g,hg,ht⟩ := transitive P U L hs ha hb
  exact ⟨g,hl g hg,ht⟩

theorem twist_transport
    (he : ∀ g h, (π (conjH H g h)).toAdd = ρ g (π h).toAdd)
    {L M : Subgroup G} {x z : AddChar N ℂ}
    (hl : ∀ g ∈ L, dualAction ρ g x = x) (hm : ∀ g ∈ M, dualAction ρ g z = z)
    (hul : (U.restrict L).Scalar) (hum : (U.restrict M).Scalar)
    (hvl : (V.restrict L).Scalar) (hvm : (V.restrict M).Scalar)
    {a b : A} (ha : a ∈ types P U) (hb : b ∈ types P V)
    (ht : twist P π x a = twist P π z b) :
    Transport (dualAction ρ) (extension P π U) (extension P π V) x z := by
  let := (types_nonempty P U).to_subtype
  let := (types_nonempty P V).to_subtype
  exact (system P π).witness (dualAction ρ) (action P) (types P U) (types P V)
    (act_twist P π ρ he) (mem_types_act P U) (mem_types_act P V)
    (test_transitive P U ρ hl hul) (test_transitive P U ρ hm hum)
    (test_transitive P V ρ hl hvl) (test_transitive P V ρ hm hvm) ha hb ht

end LogRank.Interaction.Clifford
