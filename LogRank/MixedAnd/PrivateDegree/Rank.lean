module
public import LogRank.MixedAnd.PrivateDegree.Spec
public import LogRank.Ordered.Factors

/-!
# Matching products and their rank weights

The tests may take arbitrary real values. A test is active wherever
its value is nonzero. Thus a matching product detects simultaneous
activation without assumptions on signs.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset Fractional TwoThirds
open scoped Classical

variable {I A X Y : Type}

lemma Separated.add {L : A → Finset I} {B : Finset A} {a : A}
    (h : Separated L B) (hd : ∀ j ∈ B, Disjoint (L a) (L j)) :
    Separated L (insert a B) := by
  intro i hi j hj hn
  rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
  · contradiction
  · exact hd _ hj'
  · exact (hd _ hi').symm
  exact h _ hi' _ hj' hn

lemma Separated.one (L : A → Finset I) (a : A) : Separated L {a} := by
  intro i hi j hj hn
  exact (hn ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim

structure Tests (I A X Y : Type) where
  K : Finset A
  L : A → Finset I
  g : A → X → Y → ℝ
  pos : ∀ a ∈ K, (L a).Nonempty

namespace Tests

variable (D : Tests I A X Y) {U U' : Finset X} {V V' : Finset Y} {s d : ℕ}

def Matching (U : Finset X) (V : Finset Y) (s : ℕ) :=
  ∀ x ∈ U, ∀ y ∈ V, ∀ B ⊆ D.K, Separated D.L B → (∀ a ∈ B, D.g a x y ≠ 0) → B.card ≤ s

def Hit (p : ℕ) (x : X) (y : Y) (J : Finset I) :=
  J.card ≤ p ∧ ∀ a ∈ D.K, D.g a x y ≠ 0 → ¬ Disjoint (D.L a) J

def groups (s : ℕ) := (D.K.powersetCard s).filter (Separated D.L)
def product (B : Finset A) := Matrix.of fun x y => ∏ a ∈ B, D.g a x y
def wt (U : Finset X) (V : Finset Y) (B : Finset A) := rankOn (D.product B) U V
def mass (U : Finset X) (V : Finset Y) (s : ℕ) := ∑ B ∈ D.groups s, D.wt U V B

lemma groups_spec {B : Finset A} (hb : B ∈ D.groups s) :
    B ⊆ D.K ∧ B.card = s ∧ Separated D.L B := by
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  obtain ⟨hk,hc⟩ := mem_powersetCard.mp hb
  exact ⟨hk,hc,hs⟩

lemma strips (hu : U' ⊆ U) (hv : V' ⊆ V) :
    D.mass U' V s + D.mass U V' s ≤ D.mass U V s + D.mass U' V' s := by
  unfold mass
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun B _ => MixedAnd.rank_strips (D.product B) hu hv

lemma shrink (h : D.Matching U V s) (hu : U' ⊆ U) (hv : V' ⊆ V) : D.Matching U' V' s :=
  fun x hx y hy => h x (hu hx) y (hv hy)

lemma no_active (h : D.Matching U V 0) (p : ℕ) :
    ∀ x ∈ U, ∀ y ∈ V, D.Hit p x y ∅ := by
  intro x hx y hy
  refine ⟨by simp,fun a ha hn => ?_⟩
  have hh := h x hx y hy {a} (singleton_subset_iff.mpr ha) (.one D.L a) (by simpa)
  simp at hh

lemma step_down (h : D.Matching U V (s+1)) (hz : D.mass U V (s+1) = 0) :
    D.Matching U V s := by
  intro x hx y hy B hb hsep hact
  have hc := h x hx y hy B hb hsep hact
  by_contra hn
  have hm : B ∈ D.groups (s+1) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hb,by omega⟩,hsep⟩
  have hw : D.wt U V B = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz B hm
  exact (prod_ne_zero_iff.mpr hact) ((MixedAnd.rank_zero_iff _ _ _).mp hw x hx y hy)

lemma mass_bound [Fintype X] [Fintype Y] {u v : ℕ} (hk : D.K.card ≤ 2^u)
    (hr : ∀ a ∈ D.K, (Matrix.of (D.g a)).rank ≤ 2^v) (U : Finset X) (V : Finset Y) (s : ℕ) :
    D.mass U V s ≤ 2^(s*(u+v)) := by
  have hc : (D.groups s).card ≤ (2^u)^s := by
    refine (card_filter_le ..).trans ?_
    rw [card_powersetCard]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hk _)
  rw [Nat.mul_comm s,pow_mul,pow_add,mul_pow]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun B hb => ?_
  obtain ⟨hsub,hc,_⟩ := D.groups_spec hb
  refine (rankOn_mono _ (subset_univ _) (subset_univ _)).trans ?_
  rw [rankOn_univ,← hc]
  exact (Factors.product B D.g fun a ha => (Factors.full (D.g a)).relax (hr a (hsub ha))).rank_le

end Tests
end LogRank.PrivateDegree
