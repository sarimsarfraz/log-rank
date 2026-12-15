module

public import LogRank.Imprimitive.System
public import LogRank.Imprimitive.Blocks
public import LogRank.Interaction.Clifford.Transitive

/-!
# The local faithful images are strictly smaller in degree
-/

@[expose] public section
noncomputable section
namespace LogRank.Imprimitive
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open scoped Classical Matrix commutatorElement

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ]
  {U : URep D δ} {r : ℕ} {B : ℝ}

open Charts

variable {A : Type} [Fintype A] {H : Subgroup D} [H.Normal]
  (P : Table H A) (U : URep D δ)

lemma ker_le (i : ↥(types P U)) :
    (onTypes P U).rangeRestrict.ker ≤ inertia (action P) i.val := by
  intro g hg
  have he : onTypes P U g = 1 :=
    congrArg (fun x : (onTypes P U).range => x.val) (MonoidHom.mem_ker.mp hg)
  rw [mem_inertia,action_apply,← onTypes_apply,he,Equiv.Perm.one_apply]

/-- The blocks are the isotypic subspaces for an arbitrary normal
subgroup H. For each local group take the faithful image of the
stabilizer acting on its subspace. -/
def constituentBlocks (hu : Function.Injective U.mat) : Blocks D ↥(types P U) where
  act := onTypes P U
  L i := inertia (action P) i.val
  le := ker_le P U
  Q i := Image ((isotypic P U).block i.val)
  φ i := project _
  onto i := surjective _
  detect x hx := by
    apply Subtype.ext
    apply detect (isotypic P U) hu
    intro a ha
    rw [isotypic_labels] at ha
    let i : ↥(types P U) := ⟨a,ha⟩
    exact acts_on_block (isotypic P U) a (inclusion (ker_le P U i) x) (hx i)

theorem card_labels : Fintype.card ↥(types P U) ≤ Fintype.card δ := by
  rw [Fintype.card_coe,← isotypic_labels]
  exact (isotypic P U).card_le

theorem degree_local {n : ℕ} (hc : 1 < (types P U).card)
    (hd : Fintype.card δ ≤ n+1) (i : ↥(types P U)) :
    0 < (isotypic P U).dim i.val ∧ Fintype.card (Fin ((isotypic P U).dim i.val)) ≤ n := by
  have hi : i.val ∈ (isotypic P U).labels := by rw [isotypic_labels]; exact i.property
  have lt := smaller_dim (isotypic P U) (by rwa [isotypic_labels]) hi
  exact ⟨(isotypic P U).dim_pos hi,by rw [Fintype.card_fin]; omega⟩

theorem profile_local {n : ℕ} (h : ProfileBound n B)
    (hu : Function.Injective U.mat) (hc : 1 < (types P U).card)
    (hd : Fintype.card δ ≤ n+1) (i : ↥(types P U)) :
    Chief.Profile ((constituentBlocks P U hu).Q i) B := by
  let V := (isotypic P U).block i.val
  obtain ⟨hl,hh⟩ := degree_local P U hc hd i
  have : NeZero ((isotypic P U).dim i.val) := ⟨hl.ne'⟩
  have : Finite (Image V) := Finite.of_surjective _ (surjective V)
  have : Fintype (Image V) := Fintype.ofFinite _
  exact h (Image V) _ (faithful V) (injective V) hh

theorem quotient_local {n : ℕ} (h : AltSlots.NormalizerBound n B)
    (hu : Function.Injective U.mat) (hc : 1 < (types P U).card)
    (hd : Fintype.card δ ≤ n+1) (T : Subgroup D) [T.Normal]
    (ht : (U.restrict T).Scalar) (i : ↥(types P U)) :
    Sections.Small ((constituentBlocks P U hu).Q i ⧸ (constituentBlocks P U hu).target T i) B := by
  let V := (isotypic P U).block i.val
  obtain ⟨hl,hh⟩ := degree_local P U hc hd i
  have : NeZero ((isotypic P U).dim i.val) := ⟨hl.ne'⟩
  have : Finite (Image V) := Finite.of_surjective _ (surjective V)
  have : Fintype (Image V) := Fintype.ofFinite _
  have hs := scalar_image V _ (scalar_block (isotypic P U) T ht i.val)
  let K := T.subgroupOf (inertia (action P) i.val)
  have : (K.map (project V)).Normal := (Subgroup.normal_comap _).map _ (surjective V)
  exact h (Image V) _ (faithful V) (injective V) hh (K.map (project V)) hs

end LogRank.Imprimitive
