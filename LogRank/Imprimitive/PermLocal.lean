module

public import LogRank.Imprimitive.PermGeometry
public import LogRank.Imprimitive.Blocks

/-!
# The permutation groups on individual blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open MulAction Subgroup Imprimitive
open scoped Classical Pointwise

variable {D α : Type} [Group D] [MulAction D α]

abbrev within (D : Type) [Group D] [MulAction D α] (B : Set α) :=
  toPermHom (stabilizer D B) ↥B

/-- Project the point stabilizer of B as an element of the power set
to its induced group on the points of B. -/
abbrev induced (D : Type) [Group D] [MulAction D α] (B : Set α) :=
  (within D B).rangeRestrict

lemma mem_invariant_ker (B : Set α) (i : ↥(orbit D B)) :
    (toPermHom D ↥(orbit D B)).rangeRestrict.ker ≤ stabilizer D i.val := by
  intro g hg
  have h : toPermHom D ↥(orbit D B) g = 1 :=
    congrArg (fun x : (toPermHom D ↥(orbit D B)).range => x.val) (MonoidHom.mem_ker.mp hg)
  exact congrArg Subtype.val (show toPermHom D ↥(orbit D B) g i = i from
    DFunLike.congr_fun h i)

lemma fixed_point {B : Set α} (g : stabilizer D B) (h : induced D B g = 1) {x : α}
    (hx : x ∈ B) : (g:D) • x = x := by
  have hv : within D B g = 1 :=
    congrArg (fun y : (within D B).range => y.val) h
  exact congrArg (fun y : B => y.val) (DFunLike.congr_fun hv (⟨x,hx⟩ : B))

theorem local_transitive {B : Set α} (hb : IsBlock D B)
    (T : Subgroup D) [IsPretransitive T α] :
    IsPretransitive ((T.subgroupOf (stabilizer D B)).map (induced D B)) ↥B := by
  constructor
  intro x y
  obtain ⟨t,ht⟩ := exists_smul_eq T (x:α) (y:α)
  have hfix : (t:D) ∈ stabilizer D B :=
    isBlock_iff_smul_eq_of_mem.mp hb x.property (show (t:D) • (x:α) ∈ B from ht.symm ▸ y.property)
  let u : stabilizer D B := ⟨t,hfix⟩
  exact ⟨⟨induced D B u,Subgroup.mem_map.mpr ⟨u,t.property,rfl⟩⟩,Subtype.ext ht⟩

variable [FaithfulSMul D α] [IsPretransitive D α]

/-- Translates of one block give a system of permutation actions. -/
def family (B : Set α) (hb : B.Nonempty) : Blocks D ↥(orbit D B) where
  act := toPermHom D _
  L i := stabilizer D i.val
  le := mem_invariant_ker B
  Q i := (within D i.val).range
  φ i := induced D i.val
  onto i := (within D i.val).rangeRestrict_surjective
  detect g hg := by
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := α)
    intro x
    obtain ⟨i,hi⟩ := in_translate (D := D) B hb x
    exact (fixed_point _ (hg i) hi).trans (one_smul D x).symm

end LogRank.PermNormalizer
