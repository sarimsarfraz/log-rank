module

public import LogRank.Interaction.Tensor.Transfer
public import LogRank.Interaction.Solvable.Order

/-! The joint faithful image of two finite unitary representations. -/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)

def sumRep : URep G (α ⊕ β) where
  mat := {
    toFun g := Matrix.fromBlocks (a.mat g) 0 0 (b.mat g)
    map_one' := by rw [map_one,map_one,Matrix.fromBlocks_one]
    map_mul' g h := by simp [Matrix.fromBlocks_multiply] }
  inv g := by
    change Matrix.fromBlocks (a.mat g⁻¹) 0 0 (b.mat g⁻¹) =
      (Matrix.fromBlocks (a.mat g) 0 0 (b.mat g))ᴴ
    simp [a.inv,b.inv,Matrix.fromBlocks_conjTranspose]

abbrev Image := (sumRep a b).mat.toHomUnits.range

abbrev quotient : G →* Image a b := (sumRep a b).mat.toHomUnits.rangeRestrict

theorem surjective : Function.Surjective (quotient a b) := MonoidHom.rangeRestrict_surjective _

def model : URep (Image a b) (α ⊕ β) where
  mat := (Units.coeHom _).comp (Image a b).subtype
  inv g := by
    obtain ⟨t,rfl⟩ := surjective a b g
    rw [← map_inv]
    exact (sumRep a b).inv t

theorem model_faithful : Function.Injective (model a b).mat :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem quotient_eq (g t : G) :
    quotient a b g = quotient a b t ↔ a.mat g = a.mat t ∧ b.mat g = b.mat t := by
  rw [← (model_faithful a b).eq_iff]
  change Matrix.fromBlocks (a.mat g) 0 0 (b.mat g) =
    Matrix.fromBlocks (a.mat t) 0 0 (b.mat t) ↔ _
  simp only [Matrix.fromBlocks_inj,true_and]

theorem ker_quotient : (quotient a b).ker = a.ker ⊓ b.ker := by
  ext g
  rw [MonoidHom.mem_ker,← map_one (quotient a b),quotient_eq,map_one,map_one,
    Subgroup.mem_inf,URep.mem_ker,URep.mem_ker]

theorem image_size : (a.ker ⊓ b.ker).index = Nat.card (Image a b) := by
  have h : (quotient a b).ker = (sumRep a b).mat.toHomUnits.ker := by
    ext
    exact Subtype.ext_iff
  rw [← ker_quotient,h,Subgroup.index_ker]

variable [Finite G] [Group.IsSolvable G]

theorem index_bound {B : ℝ}
    (hB : ∀ N : Subgroup (Image a b), N.Normal → IsMulCommutative N →
      Real.log (Nat.card N:ℝ) ≤ B) :
    Real.log ((a.ker ⊓ b.ker).index:ℝ) ≤
      Solvable.orderCost B (Fintype.card α + Fintype.card β) := by
  let : Finite (Image a b) := Finite.of_surjective _ (surjective a b)
  let : Group.IsSolvable (Image a b) := Group.isSolvable_of_surjective (surjective a b)
  rw [image_size,← Fintype.card_sum]
  exact Solvable.order_bound (model a b) (model_faithful a b) hB

end LogRank.Interaction.Tensor
