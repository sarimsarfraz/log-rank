module

public import LogRank.Inventory.Balance.Split

/-! The total mass of the maximizing partition products is bounded
in terms of the total mass of the individual block weights. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance

variable {V I : Type} {d : ℕ}

structure System (I V : Type) (d : ℕ) where
  S : Finset I
  e : I → Multiset V
  p : I → ℝ
  nn : ∀ i ∈ S, 0 ≤ p i
  total : ∑ i ∈ S, p i = 1
  inj : Function.Injective e
  deg : ∀ i ∈ S, (e i).card ≤ d

def Down (U : Finset (Multiset V)) : Prop :=
  ∀ x ∈ U, ∀ y ≤ x, y ∈ U

def layer (U : Finset (Multiset V)) (n : ℕ) : Finset (Multiset V) :=
  U.filter fun x => x.card ≤ n

variable [DecidableEq V] {U : Finset (Multiset V)} {x : Multiset V}

lemma Weights.head (t : Weights V) (hx : x ≠ 0) :
    ∃ a b, a ≠ 0 ∧ x = a + b ∧ t.M x ≤ t a * t.M b := by
  rcases (t.best x).cases' with h|⟨a, b, v, he, hv, hn, hh⟩
  · exact (hx h.1).elim
  exact ⟨a, b, hn, he, hv.le.trans (mul_le_mul_of_nonneg_left hh.bound (t.nn _))⟩

lemma Weights.layer_step (t : Weights V) (hu : Down U) (n : ℕ) :
    ∑ x ∈ (layer U (n + 1)).erase 0, t.M x ≤
      (∑ a ∈ U, t a) * ∑ b ∈ layer U n, t.M b := by
  let L := (layer U (n+1)).erase 0
  have hex (x : Multiset V) (hx : x ∈ L) :
      ∃ p : Multiset V × Multiset V, p ∈ U ×ˢ layer U n ∧
        x = p.1 + p.2 ∧ t.M x ≤ t p.1 * t.M p.2 := by
    obtain ⟨hx, hmem⟩ := mem_erase.mp hx
    obtain ⟨hU, hc⟩ := mem_filter.mp hmem
    obtain ⟨a, b, hn, rfl, h⟩ := t.head hx
    refine ⟨(a, b), mem_product.mpr ⟨hu _ hU _ (Multiset.le_add_right _ _),
      mem_filter.mpr ⟨hu _ hU _ (Multiset.le_add_left _ _), ?_⟩⟩, rfl, h⟩
    rw [Multiset.card_add] at hc
    have hh := Multiset.card_pos.mpr hn
    change b.card ≤ n
    omega
  choose! p hp using hex
  rw [sum_mul_sum, ← sum_product']
  apply sum_le_sum_of_injOn p
  · intro x hx y hy he
    rw [(hp x hx).2.1, (hp y hy).2.1, he]
  · exact image_subset_iff.mpr fun x hx => (hp x hx).1
  · exact fun x hx => (hp x hx).2.2
  exact fun _ _ _ => mul_nonneg (t.nn _) (t.M_nn _)

lemma Weights.layers (t : Weights V) (hu : Down U) (n : ℕ) :
    ∑ x ∈ layer U n, t.M x ≤ (1 + ∑ a ∈ U, t a) ^ n := by
  have hs := sum_nonneg (s := U) (fun x _ => t.nn x)
  induction n with
  | zero =>
    have h : layer U 0 ⊆ {0} := by
      intro x hx
      exact mem_singleton.mpr (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
        (mem_filter.mp hx).2))
    exact (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => t.M_nn x)).trans_eq (by simp)
  | succ n ih =>
    let L := layer U (n+1)
    have hzero : (∑ x ∈ L, t.M x) ≤ 1 + ∑ x ∈ L.erase 0, t.M x := by
      by_cases hx : (0 : Multiset V) ∈ L
      · rw [← t.M_zero]
        exact (add_sum_erase L t.M hx).symm.le
      rw [erase_eq_of_notMem hx]
      exact le_add_of_nonneg_left zero_le_one
    rw [pow_succ', add_mul, one_mul]
    exact hzero.trans (add_le_add (one_le_pow₀ (le_add_of_nonneg_right hs))
      ((t.layer_step hu n).trans (mul_le_mul_of_nonneg_left ih hs)))

namespace System

variable (X : System I V d)

def support := X.S.biUnion fun i => subs (X.e i)

@[simp] lemma mem_support : x ∈ X.support ↔ ∃ i ∈ X.S, x ≤ X.e i := by
  simp [support]

lemma down : Down X.support := by
  intro x hx y hy
  obtain ⟨i, hi, hh⟩ := X.mem_support.mp hx
  exact X.mem_support.mpr ⟨i, hi, hy.trans hh⟩

lemma supported (i : I) (hi : i ∈ X.S) : X.e i ∈ X.support :=
  X.mem_support.mpr ⟨i, hi, le_rfl⟩

lemma size (hx : x ∈ X.support) : x.card ≤ d := by
  obtain ⟨i, hi, h⟩ := X.mem_support.mp hx
  exact (Multiset.card_le_card h).trans (X.deg _ hi)

lemma mass_bound (t : Weights V) :
    ∑ i ∈ X.S, t.M (X.e i) ≤ (1 + ∑ a ∈ X.support, t a) ^ d := by
  refine le_trans ?_ (t.layers X.down d)
  exact sum_le_sum_of_injOn X.e X.inj.injOn
    (image_subset_iff.mpr fun i hi => mem_filter.mpr ⟨X.supported i hi, X.deg i hi⟩)
    (fun _ _ => le_rfl) (fun x _ _ => t.M_nn x)

/-- Inclusion probability of a block under weights on the monomials. -/
def marginal (p : I → ℝ) (x : Multiset V) : ℝ :=
  ∑ i ∈ X.S with x ≤ X.e i, p i

lemma marginal_nn {p : I → ℝ} (hp : ∀ i ∈ X.S, 0 ≤ p i) (x : Multiset V) :
    0 ≤ X.marginal p x := sum_nonneg fun i hi => hp i (mem_filter.mp hi).1

lemma marginal_zero {p : I → ℝ} (hx : x ∉ X.support) : X.marginal p x = 0 := by
  apply sum_eq_zero
  intro i hi
  exact (hx (X.mem_support.mpr ⟨i, mem_filter.mp hi⟩)).elim

lemma marginal_self {p : I → ℝ} (hp : ∀ i ∈ X.S, 0 ≤ p i) {i : I} (hi : i ∈ X.S) :
    p i ≤ X.marginal p (X.e i) :=
  single_le_sum (fun i h => hp i (mem_filter.mp h).1) (mem_filter.mpr ⟨hi, le_rfl⟩)

lemma marginal_sum {p : I → ℝ} (hp : ∀ i ∈ X.S, 0 ≤ p i) (h₁ : ∑ i ∈ X.S, p i = 1) :
    ∑ x ∈ X.support, X.marginal p x ≤ 2 ^ d := by
  simp only [marginal, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ X.S, (2 : ℝ) ^ d * p i := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h : X.support.filter (fun x => x ≤ X.e i) ⊆ subs (X.e i) :=
        fun _ hx => mem_subs.mpr (mem_filter.mp hx).2
      have hc := (card_le_card h).trans ((subs_card _).trans
        (Nat.pow_le_pow_right (by decide) (X.deg i hi)))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hp i hi)
    _ = _ := by rw [← mul_sum, h₁, mul_one]

end System
end LogRank.Balance
