module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Few generators transitive on the cosets of a subgroup

Successively adjoin elements of the normalizer outside the current
subgroup. Each step at least halves the index. Reading the resulting
products in reverse order gives the desired factorization, without
choosing a minimal transitive subgroup.
-/
@[expose] public section
noncomputable section
open scoped Classical Pointwise
open Finset
namespace LogRank.Nilpotent

variable {G : Type} [Group G]

def Covers (X : Finset G) (J : Subgroup G) : Prop :=
  ∀ g : G, ∃ t ∈ Subgroup.closure (X : Set G), ∃ j ∈ J, t * j = g

lemma Covers.adjoin {X : Finset G} {J : Subgroup G} {x : G}
    (h : Covers X (Subgroup.zpowers x ⊔ J)) (hx : x ∈ Subgroup.normalizer (J : Set G)) :
    Covers (insert x X) J := by
  intro g
  obtain ⟨t,ht,y,hy,rfl⟩ := h g
  change y ∈ ((Subgroup.zpowers x ⊔ J : Subgroup G) : Set G) at hy
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ (Subgroup.zpowers_le.mpr hx)] at hy
  obtain ⟨z,hz,j,hj,rfl⟩ := Set.mem_mul.mp hy
  refine ⟨t*z, Subgroup.mul_mem _ ?_ ?_, j,hj,mul_assoc _ _ _⟩
  · exact Subgroup.closure_mono (show (X : Set G) ⊆ ↑(insert x X) from subset_insert _ _) ht
  exact Subgroup.zpowers_le.mpr
    (Subgroup.subset_closure (show x ∈ ((insert x X : Finset G) : Set G) from
      mem_insert_self _ _)) hz

section Finite
variable [Finite G]

lemma halve_index {J H : Subgroup G} (h : J < H) : 2 * H.index ≤ J.index := by
  have hne : J.relIndex H ≠ 1 := mt Subgroup.relIndex_eq_one.mp h.not_ge
  have hp : 0 < J.relIndex H := (show 0 < (J.subgroupOf H).index from Subgroup.index_pos)
  exact (Nat.mul_le_mul_right H.index (by omega : 2 ≤ J.relIndex H)).trans_eq
    (Subgroup.relIndex_mul_index h.le)

lemma generators_aux (h : NormalizerCondition G) (n : ℕ) :
    ∀ J : Subgroup G, J.index = n → ∃ X : Finset G, 2 ^ X.card ≤ J.index ∧ Covers X J := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro J hJ
    by_cases hj : J = ⊤
    · subst J
      exact ⟨∅, by simp, fun g => ⟨1, Subgroup.one_mem _, g, Subgroup.mem_top g, one_mul _⟩⟩
    obtain ⟨x,hx,hx'⟩ := IsConcreteLE.exists_of_lt (h J (lt_top_iff_ne_top.mpr hj))
    let K := Subgroup.zpowers x ⊔ J
    have hlt : J < K := lt_of_le_not_ge le_sup_right
      (fun he => hx' (he ((show Subgroup.zpowers x ≤ K from le_sup_left) (Subgroup.mem_zpowers x))))
    have hhalf := halve_index hlt
    have hp : 0 < K.index := Subgroup.index_pos
    obtain ⟨X,hX,hcov⟩ := ih K.index (by omega) K rfl
    refine ⟨insert x X, ?_, hcov.adjoin hx⟩
    calc
      _ ≤ 2 ^ (X.card + 1) := Nat.pow_le_pow_right (by decide) (card_insert_le _ _)
      _ = 2 * 2 ^ X.card := by rw [pow_succ']
      _ ≤ _ := (Nat.mul_le_mul_left _ hX).trans hhalf

lemma generators {c : ℕ} (hn : Subgroup.upperCentralSeries G c = ⊤) (J : Subgroup G) :
    ∃ X : Finset G, 2 ^ X.card ≤ J.index ∧ Covers X J := by
  let : Group.IsNilpotent G := ⟨⟨c,hn⟩⟩
  exact generators_aux Group.normalizerCondition_of_isNilpotent J.index J rfl

end Finite

/-- Products of fewer than c elements of X, allowing repetitions. -/
def words (X : Finset G) : ℕ → Finset G
  | 0 => ∅
  | c+1 => insert 1 (X.biUnion fun x => (words X c).image (x * ·))

lemma words_card (X : Finset G) (c : ℕ) :
    (words X c).card ≤ ∑ i ∈ range c, X.card ^ i := by
  induction c with
  | zero => simp [words]
  | succ c ih =>
    rw [words, sum_range_succ', pow_zero]
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    calc
      _ ≤ ∑ _x ∈ X, (words X c).card :=
        card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
      _ ≤ ∑ _x ∈ X, ∑ i ∈ range c, X.card ^ i := sum_le_sum fun _ _ => ih
      _ = _ := by simp only [sum_const, smul_eq_mul, mul_sum, pow_succ']

lemma mem_words {X : Finset G} {c : ℕ} {x w : G} (hx : x ∈ X) (hw : w ∈ words X c) :
    x * w ∈ words X (c+1) := by
  rw [words]
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨w,hw,rfl⟩⟩)

lemma words_mono (X : Finset G) (c : ℕ) : words X c ⊆ words X (c+1) := by
  induction c with
  | zero => simp [words]
  | succ c ih =>
    intro w hw
    rw [words] at hw
    rcases mem_insert.mp hw with he|hm
    · rw [he, words]
      exact mem_insert_self _ _
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact mem_words hx (ih hu)

end LogRank.Nilpotent
