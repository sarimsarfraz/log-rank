module

public import LogRank.AltSlots.Spec

/-!
# Choosing isometric embeddings by evaluating a column
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G A ι : Type} [Group G] [Fintype G] [Fintype A] [Fintype ι] [DecidableEq ι]
  {N : Subgroup G} (P : Table N A) (U : URep G ι) (a : A)

open scoped ComplexOrder

/-- Restrict an intertwiner to a single column. Schur's lemma makes this
evaluation injective and identifies the column pairing with the scalar
in the full matrix product. -/
def column :
    ((U.restrict N).inter (P.rep a)) →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun M := WithLp.toLp 2 (fun i => M.val i ⟨0,P.pos a⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma column_gram (M T : (U.restrict N).inter (P.rep a)) :
    M.valᴴ * T.val = ⟪column P U a M,column P U a T⟫_ℂ • (1 : Matrix _ _ ℂ) := by
  obtain ⟨z,hz⟩ := P.schur a _ (URep.inter_mul (URep.inter_adjoint M.property) T.property)
  let j : Fin (P.dim a) := ⟨0,P.pos a⟩
  have he : (M.valᴴ * T.val) j j = ⟪column P U a M,column P U a T⟫_ℂ := by
    rw [Matrix.mul_apply]
    change _ = ⟪WithLp.toLp 2 (fun i => M.val i j), WithLp.toLp 2 (fun i => T.val i j)⟫_ℂ
    rw [EuclideanSpace.inner_toLp_toLp,dotProduct_comm]
    rfl
  rw [← he,hz,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

lemma column_injective : Function.Injective (column P U a) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro M hM
  have he : column P U a M = 0 := hM
  change M = 0
  apply Subtype.ext
  change M.val = 0
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [column_gram,he,inner_zero_left,zero_smul,Matrix.trace_zero]

theorem orthogonal_family :
    ∃ J : Fin (P.multiplicity (U.restrict N) a) → Matrix ι (Fin (P.dim a)) ℂ,
      (∀ i, J i ∈ (U.restrict N).inter (P.rep a)) ∧
      ∀ i j, (J i)ᴴ * J j = if i = j then 1 else 0 := by
  let L := column P U a
  have hd : finrank ℂ L.range = P.multiplicity (U.restrict N) a :=
    LinearMap.finrank_range_of_inj (column_injective P U a)
  let b := (stdOrthonormalBasis ℂ L.range).reindex (finCongr hd)
  have hb (i) : ∃ M, column P U a M = (b i).val := (b i).property
  choose M hM using hb
  refine ⟨fun i => (M i).val,fun i => (M i).property,fun i j => ?_⟩
  rw [column_gram,hM,hM]
  have he : ⟪(b i).val,(b j).val⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  rw [he]
  split
  · exact one_smul ℂ _
  · exact zero_smul ℂ _

end LogRank.AltSlots
