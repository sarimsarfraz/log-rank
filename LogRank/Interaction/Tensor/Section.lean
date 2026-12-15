module

public import LogRank.Interaction.Tensor.Spectrum
public import LogRank.Interaction.Orbit.Conjugation

/-!
# Pulling an abelian normal subgroup back from a joint image

Only the section of the acting group needs to be normal. Its quotient
can be written additively even when the preimage is noncommutative.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)
open Clifford
open Real (log)
open scoped IsMulCommutative

def LargeSection (B : ℝ) : Prop :=
  ∃ (H : Subgroup G) (_ : H.Normal) (N : Type) (_ : AddCommGroup N) (_ : Fintype N)
    (π : H →* Multiplicative N) (ρ : G →* AddMonoid.End N),
    Function.Surjective π ∧
    (∀ g h, (π (conjH H g h)).toAdd = ρ g (π h).toAdd) ∧
    Factors π a ∧ Factors π b ∧ JointlyFaithful π a b ∧ B < log (Nat.card N:ℝ)

variable [Fintype G]

theorem large_section {B : ℝ} (N : Subgroup (Image a b)) [N.Normal] [IsMulCommutative N]
    (hN : B < log (Nat.card N:ℝ)) : LargeSection a b B := by
  let q := quotient a b
  let H := N.comap q
  let π : H →* Multiplicative (Additive N) := q.subgroupComap N
  let ρ := (conjugation N).comp q
  let : Fintype (Image a b) := Fintype.ofSurjective q (surjective a b)
  have hk (h : H) : π h = 1 ↔ a.mat (h:G) = 1 ∧ b.mat (h:G) = 1 := by
    change q.subgroupComap N h = 1 ↔ _
    rw [Subtype.ext_iff]
    change q (h:G) = 1 ↔ _
    rw [← map_one q,quotient_eq,map_one,map_one]

  refine ⟨H,inferInstance,Additive N,inferInstance,inferInstance,π,ρ,
    q.subgroupComap_surjective N (surjective a b),?_,fun h hh => ((hk h).mp hh).1,
    fun h hh => ((hk h).mp hh).2,fun h ha hb => (hk h).mpr ⟨ha,hb⟩,hN⟩
  intro g h
  apply Additive.toMul.injective
  apply Subtype.ext
  change q (conjH H g h : G) =
    ((conjugation N (q g) (π h).toAdd).toMul : Image a b)
  rw [conjH_apply,map_mul,map_mul,map_inv,conjugation_apply_val]
  rfl

theorem image_or_section [Group.IsSolvable G] (B : ℝ) :
    log ((a.ker ⊓ b.ker).index:ℝ) ≤ Solvable.orderCost B (Fintype.card α + Fintype.card β) ∨
    LargeSection a b B := by
  by_cases h : LargeSection a b B
  · exact Or.inr h
  left
  apply index_bound
  intro N _ _
  exact le_of_not_gt fun ht => h (large_section a b N ht)

end LogRank.Interaction.Tensor
