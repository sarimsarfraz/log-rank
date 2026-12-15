module

public import LogRank.Imprimitive.Spec
public import LogRank.Interaction.Clifford.Inertia
public import LogRank.Charts.Faithful

/-!
# Local irreducibility and faithfulness of systems of projections
-/

@[expose] public section
noncomputable section
namespace LogRank.Imprimitive
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open scoped Classical Matrix commutatorElement

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ]
  {U : URep D δ} {r : ℕ} {B : ℝ}

open Charts

variable {A : Type} [Fintype A] {β : D →* Equiv.Perm A} (S : System U β)

omit [Fintype D] in
lemma smaller_dim (h : 1 < S.labels.card) {a : A} (ha : a ∈ S.labels) :
    S.dim a < Fintype.card δ := by
  have hp : 0 < ∑ b ∈ S.labels.erase a, S.dim b :=
    sum_pos (fun b hb => S.dim_pos (mem_of_mem_erase hb))
      ((erase_nonempty ha).mpr (one_lt_card.mp h))
  rw [← S.sum_dim,← add_sum_erase _ _ ha]
  exact Nat.lt_add_of_pos_right hp

/-- Restrict a system of projections without changing its frames or labels. -/
def restrictSystem (T : Subgroup D) : System (U.restrict T) (β.comp T.subtype) where
  p := S.p
  adjoint := S.adjoint
  idem := S.idem
  orthogonal := S.orthogonal
  total := S.total
  move g := S.move g

/-- Intersecting T with a stabilizer gives an irreducible action on
the corresponding block whenever T is irreducible on the whole space. -/
theorem scalar_block (T : Subgroup D) (ht : (U.restrict T).Scalar) (a : A) :
    ((S.block a).restrict (T.subgroupOf (inertia β a))).Scalar := by
  intro M hm
  apply (restrictSystem S T).block_irreducible ht a
  rw [URep.mem_inter_iff] at hm
  apply (URep.mem_inter_iff _ _ _).mpr
  intro t
  exact hm ⟨⟨t.val.val,t.property⟩,t.val.property⟩

omit [Fintype D] in
theorem scalar_image (V : URep D δ) (T : Subgroup D) (ht : (V.restrict T).Scalar) :
    ((faithful V).restrict (T.map (project V))).Scalar := by
  intro M hm
  apply ht
  rw [URep.mem_inter_iff] at hm ⊢
  exact fun t => hm ⟨project V t,Subgroup.mem_map.mpr ⟨t,t.property,rfl⟩⟩

omit [Fintype D] in
lemma acts_on_block (a : A) (g : inertia β a) (hg : project (S.block a) g = 1) :
    U.mat (g:D) * S.p a = S.p a := by
  have hb : (S.block a).mat g = 1 :=
    (congrArg (faithful (S.block a)).mat hg).trans (map_one _)
  have hh := (S.basis a).embedding_inter U _ (S.fixed a) g
  unfold System.block at hb
  erw [hb,Matrix.mul_one] at hh
  have he := congrArg (· * (S.basis a).Jᴴ) hh
  rwa [Matrix.mul_assoc,(S.basis a).range] at he

omit [Fintype D] in
lemma detect (hu : Function.Injective U.mat) (g : D)
    (h : ∀ a ∈ S.labels, U.mat g * S.p a = S.p a) : g = 1 := by
  apply hu
  have he := sum_congr (s₁ := S.labels) rfl h
  rw [← Matrix.mul_sum,S.sum_labels,Matrix.mul_one] at he
  exact he.trans (map_one _).symm

end LogRank.Imprimitive
