module
public import LogRank.Interaction.Orbit.Annihilator
public import Mathlib.Algebra.Group.IsCommutative

/-!
# Conjugation and normal annihilators

For an abelian normal subgroup N of Q, conjugation on N induces
the action on characters by inverse pullback. A stable subgroup of
characters has a common annihilator normal in Q, with relative index
equal to the order of the character subgroup.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open scoped Classical IsMulCommutative

variable {Q : Type} [Group Q] (N : Subgroup Q) [N.Normal]

def conjugation : Q →* AddMonoid.End (Additive N) where
  toFun g := MonoidHom.toAdditive (MulAut.conjNormal (H := N) g).toMonoidHom
  map_one' := by
    rw [map_one]
    rfl
  map_mul' g h := by
    rw [map_mul]
    rfl

theorem conjugation_apply (g : Q) (x : N) :
    conjugation N g (Additive.ofMul x) =
      Additive.ofMul ((MulAut.conjNormal (H := N) g) x) := rfl

@[simp] theorem conjugation_apply_val (g : Q) (x : Additive N) :
    ((conjugation N g x).toMul : Q) = g * (x.toMul:Q) * g⁻¹ :=
  MulAut.conjNormal_apply g x.toMul

variable [IsMulCommutative N] (H : AddSubgroup (AddChar (Additive N) ℂ))

def subAnn : Subgroup N := Subgroup.toAddSubgroup.symm (annihilator H)

def normalAnn : Subgroup Q := (subAnn N H).map N.subtype

omit [N.Normal] in
theorem subAnn_index [Fintype N] : (subAnn N H).index = Nat.card H := by
  rw [← Subgroup.index_toAddSubgroup,subAnn,OrderIso.apply_symm_apply,annihilator_index]

omit [N.Normal] in
theorem normalAnn_le : normalAnn N H ≤ N := Subgroup.map_subtype_le _

omit [N.Normal] in
@[simp] theorem mem_normalAnn (x : N) :
    (x : Q) ∈ normalAnn N H ↔ Additive.ofMul x ∈ annihilator H := by
  rw [normalAnn,Subgroup.mem_map]
  constructor
  · rintro ⟨y,hy,he⟩
    have : y = x := N.subtype_injective he
    subst y
    exact hy
  exact fun h => ⟨x,h,rfl⟩

omit [N.Normal] in
theorem normalAnn_index [Fintype N] : (normalAnn N H).relIndex N = Nat.card H := by
  have he : (normalAnn N H).subgroupOf N = subAnn N H := by
    ext x
    rw [Subgroup.mem_subgroupOf,mem_normalAnn]
    rfl
  rw [Subgroup.relIndex,he,subAnn_index]

theorem normalAnn_normal (hs : Stable (dualAction (conjugation N)) H) :
    (normalAnn N H).Normal := by
  constructor
  intro x hx g
  let y : N := ⟨x,normalAnn_le N H hx⟩
  have hy : Additive.ofMul y ∈ annihilator H := (mem_normalAnn N H y).mp hx
  have hg := annihilator_stable H hs g _ hy
  rw [conjugation_apply] at hg
  have h := (mem_normalAnn N H _).mpr hg
  rw [MulAut.conjNormal_apply] at h
  exact h

end LogRank.Interaction
