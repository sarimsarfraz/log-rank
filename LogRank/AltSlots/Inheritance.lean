module
public import LogRank.AltSlots.Graph
public import LogRank.RelativeNormalizer.Spec

/-! Passage of a composition-factor bound to the unitary implementers. -/
@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Subgroup Chief
open scoped Classical Matrix

variable {Γ D G A : Type} [Group Γ] [Group D] [Group G] {b : ℝ}

lemma profile_comap (f : Γ →* D) (hf : Function.Surjective f)
    (hk : Group.IsSolvable f.ker) (C : Subgroup D) (hc : Profile C b) :
    Profile (C.comap f) b := by
  let g := f.subgroupComap C
  apply Profile.extension g (f.subgroupComap_surjective C hf) _ hc
  let j := (C.comap f).subtype.comp g.ker.subtype
  have hj : Function.Injective j :=
    (C.comap f).subtype_injective.comp g.ker.subtype_injective
  let k := j.codRestrict f.ker fun x =>
    MonoidHom.mem_ker.mpr (congrArg (fun z : C => (z:D)) (MonoidHom.mem_ker.mp x.property))
  have hi : Function.Injective k := fun _ _ h => hj (congrArg (fun y : f.ker => (y : Γ)) h)
  have := Group.isSolvable_of_isSolvable_injective hi
  exact Profile.of_small Sections.Small.solvable

variable [Fintype G] [Fintype A] {N : Subgroup G} [N.Normal] (P : Table N A) (a : A)

/-- The determinant restriction ensures finiteness. Only commutativity
of the scalar kernel is needed for the profile. -/
theorem kernel_solvable : Group.IsSolvable (projection₁ P a).ker := by
  apply Group.isSolvable_of_comm
  intro x y
  obtain ⟨z,hz⟩ := scalar_ker P a x
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact (MonoidHom.mem_ker.mp (x*y).property).trans
      (MonoidHom.mem_ker.mp (y*x).property).symm
  apply Subtype.ext
  change (projection₂ P a x).val * (projection₂ P a y).val =
    (projection₂ P a y).val * (projection₂ P a x).val
  rw [hz,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

theorem inherits (h : Profile N b) :
    Profile ((Subgroup.comap (projection₁ P a)
      (N.subgroupOf (inertia (action P) a))).map (projection₂ P a).rangeRestrict) b := by
  let C := N.subgroupOf (inertia (action P) a)
  let e := (Subgroup.subgroupOfEquivOfLe (le_inertia P a)).symm
  have hc : Profile C b := h.of_surjective e.toMonoidHom e.surjective
  have hp := profile_comap _ (projection₁_surjective P a) (kernel_solvable P a) _ hc
  let p := (projection₂ P a).rangeRestrict
  exact hp.of_surjective (p.subgroupMap _) (p.subgroupMap_surjective _)

end LogRank.AltSlots
