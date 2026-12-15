module

public import LogRank.ComponentTest.Line
public import LogRank.ComponentTest.Span
public import LogRank.ComponentTest.Types
public import LogRank.UnitaryBasis

/-!
# Transfer of intertwiners across a large orbit of perfect components
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G Q ι κ A : Type} [Group G] [Group Q]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {φ : G →* Q} {K : Subgroup G} {L : Subgroup Q} {U : URep G ι} {V : URep G κ}

attribute [-instance] MonoidHom.decidableMemKer

variable [Fintype G] [Finite Q] [Fintype A]
    (φ : G →* Q) (hφ : Function.Surjective φ) (L : Subgroup Q)
    (hc : Sections.Commutes (Sections.orbit L))
    (hp : ∀ B ∈ Sections.orbit L, Sections.Component B)
    (U : URep G ι)
    (hu : (U.restrict (gate φ L)).Scalar)
    (hs : 4 * Real.log (Fintype.card ι : ℝ) < (Sections.orbit L).card)

include hφ hc hp hu hs in
lemma piece_fixed (P : Table φ.ker A) (a : A) {s : G} (hs' : s ∈ gate φ L) :
    piece U P a s ∈ (U.restrict (L.comap φ)).inter (U.restrict (L.comap φ)) := by
  by_cases hn : piece U P a s = 0
  · rw [hn]
    exact Submodule.zero_mem _
  have ha : a ∈ types P U := by
    by_contra h
    exact hn (by rw [piece,projection_zero _ _ h,Matrix.zero_mul])
  apply perfect_line hφ (hp L (Sections.orbit_self L)).perfect (piece_inter U P a s)
  intro g hg
  rw [piece_move U P (fixes_type P hφ hu hc hp hs ha hg)]
  exact piece_line U P a (by
    rw [map_mul,map_mul,map_inv,mem_centralizer_iff.mp hs' (φ g) hg,
      mul_assoc,mul_inv_cancel,mul_one]) hn

include hφ hc hp hu hs in
lemma endo_transfer [Nonempty ι] :
    (U.restrict φ.ker).inter (U.restrict φ.ker) ≤
      (U.restrict (L.comap φ)).inter (U.restrict (L.comap φ)) := by
  obtain ⟨t,⟨P⟩⟩ := table_exists φ.ker
  apply endo_of_avg hu
  intro s hs'
  rw [← piece_sum U P s]
  exact Submodule.sum_mem _ fun a _ => piece_fixed φ hφ L hc hp U hu hs P a hs'

include hφ hc hp in
/-- Intertwiners over the kernel already intertwine the preimage of the product
of all components, under a single centralizer test on each representation. -/
theorem transfer [Nonempty ι] [Nonempty κ] (V : URep G κ)
    (hu : (U.restrict (gate φ L)).Scalar) (hv : (V.restrict (gate φ L)).Scalar)
    (hsu : 4 * Real.log (Fintype.card ι : ℝ) < (Sections.orbit L).card)
    (hsv : 4 * Real.log (Fintype.card κ : ℝ) < (Sections.orbit L).card) :
    (U.restrict φ.ker).inter (V.restrict φ.ker) ≤
      (U.restrict ((Sections.Joined (Sections.orbit L)).comap φ)).inter
        (V.restrict ((Sections.Joined (Sections.orbit L)).comap φ)) :=
  orbit_transfer hφ (transfer_of_endo hφ (hp L (Sections.orbit_self L)).perfect
    (endo_transfer φ hφ L hc hp U hu hsu) (endo_transfer φ hφ L hc hp V hv hsv))

end LogRank.ComponentTest
