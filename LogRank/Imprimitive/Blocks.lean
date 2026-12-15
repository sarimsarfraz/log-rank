module

public import LogRank.Imprimitive.Spec
public import LogRank.Imprimitive.Extension

/-!
# Combining the permutation and local actions on blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.Imprimitive
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open scoped Classical Matrix commutatorElement

variable {D I : Type} [Group D]

/-- Data of a permutation action and a jointly faithful family of
local actions. The local groups need only contain the common kernel. -/
structure Blocks (D I : Type) [Group D] where
  act : D →* Equiv.Perm I
  L : I → Subgroup D
  le : ∀ i, act.rangeRestrict.ker ≤ L i
  Q : I → Type
  [grp : ∀ i, Group (Q i)]
  φ : ∀ i, L i →* Q i
  onto : ∀ i, Function.Surjective (φ i)
  detect : ∀ x : act.rangeRestrict.ker, (∀ i, φ i (inclusion (le i) x) = 1) → x = 1

attribute [instance] Blocks.grp

namespace Blocks

variable (A : Blocks D I) {B : ℝ} {r : ℕ}

abbrev π := A.act.rangeRestrict

def ρ (i : I) : A.π.ker →* A.Q i := (A.φ i).comp (inclusion (A.le i))

lemma range_normal (i : I) : (A.ρ i).range.Normal := by
  have he : (A.ρ i).range = (A.π.ker.subgroupOf (A.L i)).map (A.φ i) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨inclusion (A.le i) x,x.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  rw [he]
  exact (A.π.normal_ker.subgroupOf _).map _ (A.onto i)

def target (T : Subgroup D) (i : I) : Subgroup (A.Q i) :=
  (T.subgroupOf (A.L i)).map (A.φ i)

instance target_normal (T : Subgroup D) [ht : T.Normal] (i : I) :
    (A.target T i).Normal :=
  (ht.subgroupOf _).map _ (A.onto i)

def locally (T : Subgroup D) [T.Normal] (i : I) :
    A.π.ker →* A.Q i ⧸ A.target T i :=
  (QuotientGroup.mk' (A.target T i)).comp (A.ρ i)

lemma local_commutator (T : Subgroup D) [T.Normal] (i : I) (x : A.π.ker)
    (hx : A.locally T i x = 1) (y : A.π.ker) :
    ∃ t ∈ T.subgroupOf A.π.ker, ⁅x,y⁆ * t ∈ (A.ρ i).ker := by
  obtain ⟨u,hu,he⟩ := Subgroup.mem_map.mp
    ((QuotientGroup.eq_one_iff (N := A.target T i) (A.ρ i x)).mp hx)
  have hm := commutator_mem_commutator (show (u:D) ∈ T from hu) y.property
  let t : A.π.ker := ⟨⁅(u:D),(y:D)⁆,(commutator_le_right _ _) hm⟩
  have ht : t ∈ T.subgroupOf A.π.ker := (commutator_le_left T A.π.ker) hm
  have he' : A.ρ i t = ⁅A.ρ i x,A.ρ i y⁆ := by
    change A.φ i ⁅u,inclusion (A.le i) y⁆ = _
    rw [map_commutatorElement,he]
    rfl
  exact ⟨t⁻¹,inv_mem ht,MonoidHom.mem_ker.mpr (by
    rw [map_mul,map_inv,map_commutatorElement,he',mul_inv_cancel])⟩

variable [Fintype I]

theorem core_quotient (T : Subgroup D) [T.Normal]
    (h : ∀ i, Sections.Small (A.Q i ⧸ A.target T i) B) :
    Sections.Small (A.π.ker ⧸ T.subgroupOf A.π.ker) B :=
  Sections.Small.cover_quotient _ (A.locally T) (fun i => (A.ρ i).ker)
    (fun i => (A.ρ i).normal_ker) A.detect (A.local_commutator T) h

theorem core_profile (h : ∀ i, Chief.Profile (A.Q i) B) : Chief.Profile A.π.ker B := by
  apply Chief.Profile.subdirect (fun i => (A.ρ i).rangeRestrict)
    (fun i => (A.ρ i).rangeRestrict_surjective)
  · intro x hx
    exact A.detect x fun i => congrArg (fun y : (A.ρ i).range => y.val) (hx i)
  exact fun i => (h i).subnormal (A.range_normal i).isSubnormal

variable [Nonempty I]

theorem quotient (hp : PermNormalizer.QuotientBound r B) (hi : Fintype.card I ≤ r)
    (T : Subgroup D) [hn : T.Normal]
    (ht : ∀ i j, ∃ t ∈ T, A.act t i = j)
    (h : ∀ i, Sections.Small (A.Q i ⧸ A.target T i) B) : Sections.Small (D ⧸ T) B := by
  have hs : Function.Surjective A.π := A.act.rangeRestrict_surjective
  have : (T.map A.π).Normal := hn.map _ hs
  have : MulAction.IsPretransitive (T.map A.π) I := by
    constructor
    intro i j
    obtain ⟨t,hm,he⟩ := ht i j
    exact ⟨⟨A.π t,mem_map.mpr ⟨t,hm,rfl⟩⟩,he⟩
  exact Sections.Small.quotient_extension A.π hs T (A.core_quotient T h)
    (hp _ I hi (T.map A.π))

theorem profile (hp : PermNormalizer.ProfileBound r B) (hi : Fintype.card I ≤ r)
    (h : ∀ i, Chief.Profile (A.Q i) B) : Chief.Profile D B :=
  Chief.Profile.extension A.π A.act.rangeRestrict_surjective (A.core_profile h) (hp _ I hi)

end Blocks

end LogRank.Imprimitive
