module
public import LogRank.GroupFourier.Moments
public import LogRank.Interaction.Refine
public import LogRank.UnitaryBasis.Characters

/-!
# Good restrictions and the degree potential

A good restriction has scalar commutant. Representatives are required
to have distinct characters on the subgroup. No representation table
for the subgroup is needed to state either no-fold condition. Costs
use natural logarithms of indices. The potential uses binary logarithms
of degrees, so each halving pays one full unit of weight.
-/

@[expose] public section
noncomputable section
namespace LogRank.GroupEntropy.Table
open Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

def DegreeReps (H : Subgroup G) (S F : Finset A) : Prop :=
  F ⊆ S ∧ (∀ a ∈ F, ((P.rep a).restrict H).Scalar) ∧
    ∀ a ∈ F, ∀ b ∈ F, (∀ g ∈ H, P.chi a g = P.chi b g) → a = b

def DegreeNoFold (μ : A → ℝ) (S : Finset A) (B ε : ℝ) : Prop :=
  ∀ H : Subgroup G, log (H.index:ℝ) ≤ B →
    ∃ F, P.DegreeReps H S F ∧ (∑ a ∈ S \ F, μ a) ≤ ε

def DegreeNoFoldSubnormal (μ : A → ℝ) (S : Finset A) (B ε : ℝ) : Prop :=
  ∀ H : Subgroup G, H.IsSubnormal → log (H.index:ℝ) ≤ B →
    ∃ F, P.DegreeReps H S F ∧ (∑ a ∈ S \ F, μ a) ≤ ε

def degreeCharge (f : G → ℂ) (a : A) := bits (P.dim a) * P.weight f a

def degreeLog (f : G → ℂ) := ∑ a, P.degreeCharge f a

def degreePotential (f : G → ℂ) := P.magnitude f + P.degreeLog f

variable {P} {S F : Finset A} {H J : Subgroup G} {μ : A → ℝ} {B ε : ℝ}

theorem DegreeReps.mono (h : P.DegreeReps H S F) (hle : H ≤ J) : P.DegreeReps J S F := by
  refine ⟨h.1,?_,fun a ha b hb he => h.2.2 a ha b hb fun g hg => he g (hle hg)⟩
  intro a ha D hD
  rw [URep.mem_inter_iff] at hD
  exact h.2.1 a ha D fun g => hD ⟨g,hle g.property⟩

theorem DegreeNoFold.subnormal (h : P.DegreeNoFold μ S B ε) :
    P.DegreeNoFoldSubnormal μ S B ε := fun H _ => h H

theorem DegreeNoFoldSubnormal.all [Group.IsSolvable G]
    (h : P.DegreeNoFoldSubnormal μ S (B * (1+2*B)) ε) :
    P.DegreeNoFold μ S B ε := by
  intro J hJ
  obtain ⟨H,hle,hs,hc⟩ := Interaction.Refine.small_refinement J
  have hi := Interaction.Refine.log_index_nn J
  have hu : log (H.index:ℝ) ≤ B * (1+2*B) :=
    hc.trans (mul_le_mul hJ (by linarith) (by linarith) (by linarith))
  obtain ⟨F,hF,hv⟩ := h H hs hu
  exact ⟨F,hF.mono hle,hv⟩

end LogRank.GroupEntropy.Table
