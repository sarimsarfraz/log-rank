module

public import LogRank.Interaction.Tensor.Section
public import LogRank.Interaction.Clifford.Descent

/-!
# One restriction step for fixed factors

A common singleton on the detecting subgroup bounds the order of
the abelian section. Otherwise the products have no common constituent
or both fixed degrees drop by the index of the same inertia group.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)
open Clifford
open Real (log exp)

def Step (m : ℝ) (R : ℕ) : Prop :=
  ∃ M : Subgroup G, M.index ≤ Fintype.card α * Fintype.card β ∧
    (Certifies a b M m ∨
      ∃ (J : Subgroup G) (i j : ℕ) (c : URep J (Fin i)) (d : URep J (Fin j)),
        2 ≤ J.index ∧ 0 < i ∧ 0 < j ∧
        J.index * i = Fintype.card α ∧ J.index * j = Fintype.card β ∧
        c.Scalar ∧ d.Scalar ∧ OrderBound c R ∧ OrderBound d R ∧ Transfers a b M m c d)

variable {a b} {m : ℝ} {R : ℕ}

theorem block_order {B : Type} [Fintype B] {γ : G →* Equiv.Perm B}
    (S : System a γ) (h : OrderBound a R) (y : B) : OrderBound (S.block y) R := by
  intro t z v hv he
  obtain ⟨w,hw,hh⟩ := S.block_eigen hv he
  exact h t z w hw hh

variable [Fintype G] {H : Subgroup G} [H.Normal]
  {A N : Type} [Fintype A] [AddCommGroup N] [Fintype N]
  (P : Table H A) (π : H →* Multiplicative N) (ρ : G →* AddMonoid.End N)
  (he : ∀ g h, (π (conjH H g h)).toAdd = ρ g (π h).toAdd)
  (hπ : Function.Surjective π) (ha : Factors π a) (hb : Factors π b)

include hπ he ha hb in
theorem step_by_quotient [Nonempty α] (hma : 0 ≤ m)
    (hia : a.Scalar) (hib : b.Scalar) (hoa : OrderBound a R) (hob : OrderBound b R)
    (M : Subgroup G) (hi : M.index ≤ Fintype.card α * Fintype.card β)
    {B : Type} [Fintype B] (r : AddChar N ℂ → B) (γ : G →* Equiv.Perm B)
    (hr : ∀ g x, r (dualAction ρ g x) = γ g (r x))
    (hh : ∀ x ∈ spectrum P π a, ∀ z ∈ spectrum P π b, Interaction.Matched P π M m x z →
      r x = r z)
    (hns : ∀ x ∈ spectrum P π a, (∀ y ∈ spectrum P π a, r y = r x) →
      (∀ y ∈ spectrum P π b, r y = r x) → False) :
    Step a b m R := by
  have hh' {i j : Type} [Fintype i] [DecidableEq i] [Nonempty i]
      [Fintype j] [DecidableEq j] [Nonempty j] (W : URep G i) (Z : URep G j)
      (hw : Permitted W M m) (hz : Permitted Z M m) :
      ∀ x ∈ spectrum P π a, ∀ z ∈ spectrum P π b, Clifford.Matched P π W Z x z → r x = r z :=
    fun x hx z hz' ht => hh x hx z hz' ⟨i,j,_,_,_,_,inferInstance,inferInstance,W,Z,hw.1,hz.1,hw.2,hz.2,ht⟩
  refine ⟨M,hi,?_⟩
  by_cases hsame : (spectrum P π a).image r = (spectrum P π b).image r
  case neg =>
    left
    apply excluded hma
    intro i j _ _ _ _ _ _ W Z hw hz
    exact Nat.eq_zero_of_not_pos fun hp => hsame (common_labels P π W Z a b ρ
      (MonoidHom.id G) he hπ ha hb r γ hr (hh' W Z hw hz) hia hib hp)
  right

  obtain ⟨x,hx⟩ := spectrum_nonempty P π a hπ ha
  let S := grouped P π a ρ (MonoidHom.id G) he hπ ha r γ hr
  let T := grouped P π b ρ (MonoidHom.id G) he hπ hb r γ hr
  have hs : r x ∈ S.labels := by
    rw [show S.labels = _ from grouped_labels P π a ρ (MonoidHom.id G) he hπ ha r γ hr]
    exact mem_image_of_mem _ hx
  have ht : S.labels = T.labels := by
    unfold S T
    rw [grouped_labels,grouped_labels,hsame]
  have ht' : r x ∈ T.labels := ht ▸ hs
  refine ⟨inertia γ (r x),S.dim (r x),T.dim (r x),S.block (r x),T.block (r x),?_,
    S.dim_pos hs,T.dim_pos ht',S.degree hia hs,T.degree hib ht',S.block_irreducible hia _,
    T.block_irreducible hib _,block_order S hoa _,block_order T hob _,?_⟩
  · rw [S.index hia hs]
    by_contra! hl
    have hle : S.labels.card ≤ 1 := by omega
    have h₁ := Finset.card_le_one.mp hle
    apply hns x hx
    · intro y hy
      exact h₁ _ (by unfold S; rw [grouped_labels]; exact mem_image_of_mem _ hy) _ hs
    · intro y hy
      exact h₁ _ (by rw [ht]; unfold T; rw [grouped_labels]; exact mem_image_of_mem _ hy) _ hs
  intro i j _ _ _ _ _ _ W Z hw hz
  exact descent P π W Z a b ρ (MonoidHom.id G) he hπ ha hb r γ hr (hh' W Z hw hz)
    hia (mem_image_of_mem r hx)

end LogRank.Interaction.Tensor
