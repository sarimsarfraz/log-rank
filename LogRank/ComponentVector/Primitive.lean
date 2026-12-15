module

public import LogRank.Interaction.Solvable.Vector
public import LogRank.Interaction.Clifford.Inertia

/-!
# A primitive action restricts isotypically to every normal subgroup
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentVector
open GroupEntropy Interaction.Solvable Interaction.Clifford Module Real
open scoped Classical InnerProductSpace Matrix

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Action G E}

variable {A : Type} [Fintype A]

/-- Orthogonal summands permuted by a primitive action have at most one
nonzero member. We work with the ranges of the corresponding projections. -/
lemma primitive_labels (h : Primitive U) {γ : G →* Equiv.Perm A}
    (S : System U.coords γ) : S.labels.card ≤ 1 := by
  let b := stdOrthonormalBasis ℂ E
  let e := LinearMap.toMatrixAlgEquiv b.toBasis
  let f := fun i => e.symm (S.p i)
  have hmat (i) : e (f i) = S.p i := e.apply_symm_apply _
  have hadj (i) : LinearMap.adjoint (f i) = f i := by
    apply e.injective
    have he : e (LinearMap.adjoint (f i)) = (e (f i))ᴴ := LinearMap.toMatrix_adjoint b b _
    rw [he,hmat,S.adjoint]
  have hne (i) (hi : i ∈ S.labels) : f i ≠ 0 := by
    intro he
    exact (S.mem_labels _).mp hi (by rw [← hmat,he,map_zero])
  have hz {i j} (hne : i ≠ j) (x : E) : f i (f j x) = 0 := by
    have he : f i * f j = 0 := by
      apply e.injective
      rw [map_mul,hmat,hmat,S.orthogonal hne,map_zero]
    rw [← mul_apply_eq_comp,he,LinearMap.zero_apply]
  have hm (g : G) (i : A) (v : E) : U.ρ g (f i v) = f (γ g i) (U.ρ g v) := by
    have he : U.ρ g * f i = f (γ g i) * U.ρ g := by
      apply e.injective
      rw [map_mul,map_mul,hmat,hmat]
      exact S.move g i
    rw [← mul_apply_eq_comp,he,mul_apply_eq_comp]
  have hblock (i : A) : Block U (LinearMap.range (f i)) := by
    rintro g _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy _ ⟨v,rfl⟩
    have he : i = γ g i := by
      by_contra hne
      apply hxy
      rw [hm,← LinearMap.adjoint_inner_right,hadj,hz hne,inner_zero_right]
    exact ⟨U.ρ g v,by rw [hm,← he]⟩
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hsur := LinearMap.range_eq_top.mp (h _ (mt LinearMap.range_eq_bot.mp (hne i hi)) (hblock i))
  by_contra hneq
  apply hne j hj
  ext v
  obtain ⟨x,rfl⟩ := hsur v
  exact hz (Ne.symm hneq) x

lemma primitive_types [Fintype G] (h : Primitive U) {H : Subgroup G} [H.Normal]
    (P : Table H A) : (types P U.coords).card ≤ 1 := by
  rw [← isotypic_labels]
  exact primitive_labels h _

end LogRank.ComponentVector
