module

public import LogRank.ComponentTest.Pairing
public import LogRank.ComponentTest.Transfer
public import LogRank.Sections.Branch

/-!
# The restriction step on a large orbit of components

The two tested representations may have different degrees. They need only be
irreducible on one centralizer preimage. The intertwiner transfer forces
off-diagonal isotypic pairings to vanish. If the supports coincide, the
restriction step uses the same inertia group for both fixed factors.
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Matrix ComplexConjugate Classical

variable {G Q α β A : Type} [Group G] [Group Q] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype A]

lemma permitted_log {M : Subgroup G} {U : URep G α} [Nonempty α] {m t : ℝ}
    (hm : 0 ≤ m) (ht : 2 * m < t) (hu : Permitted U M m) :
    4 * Real.log (Fintype.card α : ℝ) < t := by
  have hp : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hl := Real.log_le_log (pow_pos hp 3) hu.1
  rw [Real.log_exp,Real.log_pow] at hl
  norm_num at hl
  linarith only [hm,ht,hl]

variable [Fintype G]

theorem branch_of_transfer {H K M : Subgroup G} [H.Normal] (P : Table H A)
    (a : URep G α) (b : URep G β) {m : ℝ} {R : ℕ} (hm : 0 ≤ m)
    (ha : K ≤ a.ker) (hb : K ≤ b.ker) (hia : a.Scalar) (hib : b.Scalar)
    (hoa : OrderBound a R) (hob : OrderBound b R)
    (hs : 1 < (types P a).card ∨ 1 < (types P b).card)
    (ht : ∀ {i j : Type} [Fintype i] [DecidableEq i] [Nonempty i]
        [Fintype j] [DecidableEq j] [Nonempty j] (W : URep G i) (Z : URep G j),
        Permitted W M m → Permitted Z M m →
        (W.restrict K).inter (Z.restrict K) ≤ (W.restrict H).inter (Z.restrict H)) :
    Sections.Branch a b M m R := by
  let S := isotypic P a
  let T := isotypic P b
  by_cases he : S.labels = T.labels
  case neg =>
    left
    apply excluded hm
    intro i j _ _ _ _ _ _ W Z hw hz
    exact Nat.eq_zero_of_not_pos fun hpos => he (overlap_positive_labels W Z S T hia hib
      (off_diagonal (ht W Z hw hz) P ha hb) hpos)
  right
  have hn : 1 < S.labels.card := by
    rcases hs with hs | hs
    · simpa only [S,isotypic_labels] using hs
    rw [he]
    simpa only [T,isotypic_labels] using hs
  obtain ⟨x,hx⟩ := card_pos.mp (zero_lt_one.trans hn)
  have hy : x ∈ T.labels := he ▸ hx
  refine ⟨inertia (action P) x,S.dim x,T.dim x,S.block x,T.block x,?_,
    S.dim_pos hx,T.dim_pos hy,S.degree hia hx,T.degree hib hy,S.block_irreducible hia _,
    T.block_irreducible hib _,block_order S hoa _,block_order T hob _,?_⟩
  · rw [S.index hia hx]
    exact hn
  intro i j _ _ _ _ _ _ W Z hw hz
  exact overlap_descent W Z S T hia hx (off_diagonal (ht W Z hw hz) P ha hb)

theorem branch [Finite Q] (φ : G →* Q) (hφ : Function.Surjective φ) (L : Subgroup Q)
    (hc : Sections.Commutes (Sections.orbit L))
    (hp : ∀ B ∈ Sections.orbit L, Sections.Component B)
    (a : URep G α) (b : URep G β)
    (P : Table ((Sections.Joined (Sections.orbit L)).comap φ) A)
    {m : ℝ} {R : ℕ} (hm : 0 ≤ m) (hw : 2*m < (Sections.orbit L).card)
    (ha : φ.ker ≤ a.ker) (hb : φ.ker ≤ b.ker) (hia : a.Scalar) (hib : b.Scalar)
    (hoa : OrderBound a R) (hob : OrderBound b R)
    (hs : 1 < (types P a).card ∨ 1 < (types P b).card) :
    Sections.Branch a b (gate φ L) m R := by
  have : (Sections.Joined (Sections.orbit L)).Normal := Sections.orbit_normal L
  refine branch_of_transfer P a b hm ha hb hia hib hoa hob hs ?_
  intro i j _ _ _ _ _ _ W Z hw' hz
  exact transfer φ hφ L hc hp W Z hw'.2 hz.2 (permitted_log hm hw hw') (permitted_log hm hw hz)

end LogRank.ComponentTest
