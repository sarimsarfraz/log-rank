module

public import LogRank.AltSlots.Quotient
public import LogRank.AltSlots.Inheritance

/-!
# Normalizer control for the inertia quotient
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {N : Subgroup G} [N.Normal]
  (P : Table N A) (a : A)

instance finite_image :
    Finite (projection₂ P a).range :=
  Finite.of_surjective _ (projection₂ P a).rangeRestrict_surjective

def implementers : URep (projection₂ P a).range (Fin (P.dim a)) where
  mat := (Matrix.unitaryGroup _ ℂ).subtype.comp (projection₂ P a).range.subtype
  inv _ := rfl

theorem implementers_faithful : Function.Injective (implementers P a).mat :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem implementers_scalar (T : Subgroup (projection₂ P a).range)
    (ht : (Subgroup.comap (projection₁ P a)
      (N.subgroupOf (inertia (action P) a))).map (projection₂ P a).rangeRestrict ≤ T) :
    ((implementers P a).restrict T).Scalar := by
  intro M hm
  apply P.schur
  intro n
  obtain ⟨x,hx,hn⟩ := contains_rep P a n
  have hy : (projection₂ P a).rangeRestrict x ∈ T := by
    apply ht
    apply Subgroup.mem_map.mpr
    refine ⟨x,?_,rfl⟩
    change (projection₁ P a x:G) ∈ N
    exact hx.symm ▸ n.property
  rw [← hn]
  exact (URep.mem_inter_iff _ _ _).mp hm ⟨_,hy⟩

/-- The inertia quotient, modulo N and elements invisible on the
type, has only small nonabelian simple sections. -/
theorem inertia_bound {r : ℕ} {b B : ℝ} (hn : RelativeNormalizer.Bound r b B)
    (h : Chief.Profile N b) (hd : P.dim a ≤ r) :
    ∃ (L : Subgroup (inertia (action P) a)) (_ : L.Normal),
      (∀ g ∈ L, ∀ n : N, (P.rep a).mat (conjH N (g:G) n) = (P.rep a).mat n) ∧
      Sections.Small (inertia (action P) a ⧸ (N.subgroupOf (inertia (action P) a) ⊔ L)) B := by
  let f := projection₁ P a
  let p := (projection₂ P a).rangeRestrict
  have hf : Function.Surjective f := projection₁_surjective P a
  have hp : Function.Surjective p := (projection₂ P a).rangeRestrict_surjective
  let C := N.subgroupOf (inertia (action P) a)
  let L := p.ker.map f
  have hnL : L.Normal := p.normal_ker.map _ hf
  refine ⟨L,hnL,?_,?_⟩
  · intro g hg n
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hg
    have h₀ : (projection₂ P a x).val = 1 :=
      congrArg (fun y : (projection₂ P a).range => y.val.val) (MonoidHom.mem_ker.mp hx)
    have hi := projection₂_inter P a x n
    rw [h₀,Matrix.one_mul,Matrix.mul_one] at hi
    exact hi
  · let T := (C.comap f).map p
    have ht : T.Normal := (Subgroup.normal_comap f).map p hp
    have : Fintype (projection₂ P a).range := Fintype.ofFinite _
    have : NeZero (P.dim a) := ⟨Nat.ne_of_gt (P.pos a)⟩
    apply small_from_cover p hp f hf C L T le_rfl le_rfl
    exact hn _ _ (implementers P a) (implementers_faithful P a)
      (by rwa [Fintype.card_fin]) T (implementers_scalar P a T le_rfl) (inherits P a h)

end LogRank.AltSlots
