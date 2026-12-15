module

public import LogRank.RelativeNormalizer.Spec
public import LogRank.Imprimitive.Blocks

/-!
# Tracking a normal subgroup through block restrictions
-/

@[expose] public section
noncomputable section
namespace LogRank.RelativeNormalizer
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction Imprimitive
open scoped Classical Matrix commutatorElement

/-- Permutation version of the relative quotient estimate. -/
def PermBound (r : ℕ) (B C : ℝ) : Prop :=
  ∀ (D α : Type) [Group D] [Finite D] [Fintype α] [Nonempty α]
    [MulAction D α] [FaithfulSMul D α], Fintype.card α ≤ r →
    ∀ (T : Subgroup D) [T.Normal] [MulAction.IsPretransitive T α],
      Profile T B → Small (D ⧸ T) C

variable {D I : Type} [Group D] [Fintype I] {r : ℕ} {B C : ℝ}
  (A : Blocks D I)

/-- The intersection with a stabilizer has index at most the number
of blocks, with no transitivity assumption needed for this estimate. -/
lemma index_local (L T : Subgroup D) (i : I) (p : D →* Equiv.Perm I)
    (hl : ∀ g, g ∈ L ↔ p g i = i) : (L.subgroupOf T).index ≤ Fintype.card I := by
  let _ : MulAction T I := MulAction.compHom I (p.comp T.subtype)
  have he : L.subgroupOf T = stabilizer T i := by
    ext t
    exact hl t
  rw [he,index_stabilizer,← Nat.card_eq_fintype_card,← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

lemma restrict_profile (L T : Subgroup D) (h : Profile (L.subgroupOf T) B) :
    Profile (T.subgroupOf L) B := by
  let j := ((T.subtype.comp (L.subgroupOf T).subtype).codRestrict L
    (fun x => x.property)).codRestrict (T.subgroupOf L) (fun x => x.val.property)
  apply h.of_surjective j
  exact fun y => ⟨⟨⟨y.val,y.property⟩,y.val.property⟩,rfl⟩

lemma local_profile [Finite D] (h : Stable r B) (hr : Fintype.card I ≤ r)
    (T : Subgroup D) (hp : Profile T B) (i : I)
    (hl : ∀ g, g ∈ A.L i ↔ A.act g i = i) : Profile (A.target T i) B := by
  have hi := (index_local _ T i A.act hl).trans hr
  exact (restrict_profile _ T (h _ hp _ hi)).of_surjective _
    ((A.φ i).subgroupMap_surjective _)

lemma block_quotient [Nonempty I] (hp : PermBound r B C) (hi : Fintype.card I ≤ r)
    (T : Subgroup D) [hn : T.Normal] (hT : Profile T B)
    (ht : ∀ i j, ∃ t ∈ T, A.act t i = j)
    (h : ∀ i, Small (A.Q i ⧸ A.target T i) C) : Small (D ⧸ T) C := by
  have hs : Function.Surjective A.π := A.act.rangeRestrict_surjective
  have : (T.map A.π).Normal := hn.map _ hs
  have : MulAction.IsPretransitive (T.map A.π) I := by
    constructor
    intro i j
    obtain ⟨t,hm,he⟩ := ht i j
    exact ⟨⟨A.π t,mem_map.mpr ⟨t,hm,rfl⟩⟩,he⟩
  exact Small.quotient_extension A.π hs T (A.core_quotient T h)
    (hp _ I hi (T.map A.π) (hT.of_surjective _ (A.π.subgroupMap_surjective T)))

end LogRank.RelativeNormalizer
