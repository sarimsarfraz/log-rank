module

public import LogRank.Inventory.Edges
public import LogRank.Inventory.Reversible

/-!
# Polynomial escape from every accepted repartition

The edge amplitudes may be normalized or unnormalized. A good pair
has disjoint edges, with the remaining goodness test depending only
on their union. The resampling must be reversible against the product
of amplitudes within each such union. The sampling law on edges uses
the *squares* of the amplitudes.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Inventory

variable {V A : Type} [DecidableEq V] [Fintype A] [DecidableEq A]
  {S : Finset (Finset V)} {P : Finset V → Prop} {a : Finset V → A}
  {b : Finset V → ℝ} {σ : A → ℂ} {Q : A × A → A × A → ℝ}

def labels (a : Finset V → A) (e : EdgePair V) : A × A := (a e.1, a e.2)

def phases (σ : A → ℂ) (x : A × A) : ℂ := σ x.1 * σ x.2

def amplitude (b : Finset V → ℝ) (e : EdgePair V) : ℝ := b e.1 * b e.2

def accepted (S : Finset (Finset V)) (a : Finset V → A) (J : Finset V) : Finset (A × A) :=
  (partitions S J).image (labels a)

def Escapes (S : Finset (Finset V)) (P : Finset V → Prop) (a : Finset V → A)
    (e : EdgePair V) (y : A × A) : Prop :=
  Good P e ∧ y ∉ accepted S a (e.1 ∪ e.2)

def escapeProb (S : Finset (Finset V)) (P : Finset V → Prop) (a : Finset V → A)
    (Q : A × A → A × A → ℝ) (e : EdgePair V) : ℝ :=
  ∑ y, if Escapes S P a e y then Q (labels a e) y else 0

lemma escapeProb_eq (S : Finset (Finset V)) (P : Finset V → Prop) (a : Finset V → A)
    (Q : A × A → A × A → ℝ) (e : EdgePair V) :
    escapeProb S P a Q e = if Good P e then
      outside Q (accepted S a (e.1 ∪ e.2)) (labels a e) else 0 := by
  by_cases h : Good P e
  · rw [escapeProb, ite_eq_left h, outside, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simp [Escapes, h]
  simp [escapeProb, Escapes, h]

structure Test (S : Finset (Finset V)) (P : Finset V → Prop) (a : Finset V → A)
    (b : Finset V → ℝ) (σ : A → ℂ) (Q : A × A → A × A → ℝ) : Prop where
  nn : ∀ E ∈ S, 0 ≤ b E
  unit : ∀ x, ‖σ x‖ = 1
  law : ∀ e ∈ S ×ˢ S, Good P e → IsLaw (Q (labels a e))
  zero : ∀ e ∈ S ×ˢ S, Good P e → (∑ y, Q (labels a e) y • phases σ y) = 0
  inj : ∀ e ∈ S ×ˢ S, Good P e → Set.InjOn (labels a) (partitions S (e.1 ∪ e.2))
  balance : ∀ e ∈ S ×ˢ S, Good P e → ∀ f ∈ partitions S (e.1 ∪ e.2),
    amplitude b e * Q (labels a e) (labels a f) =
      amplitude b f * Q (labels a f) (labels a e)

variable (h : Test S P a b σ Q)
include h

omit [Fintype A] [DecidableEq A] h in
lemma phases_unit (hu : ∀ x, ‖σ x‖ = 1) (y : A × A) : ‖phases σ y‖ = 1 := by
  simp [phases, hu]

lemma Test.coefficient (z : V → ZMod 4) :
    ‖∑ e ∈ pool S z, amplitude b e • phases σ (labels a e)‖ ^ 2 ≤
      (pool S z).card * ∑ e ∈ pool S z,
        ((if Good P e then 0 else amplitude b e ^ 2) +
          4 * (amplitude b e ^ 2 * escapeProb S P a Q e)) := by
  by_cases hg : ∃ e ∈ pool S z, Good P e
  · obtain ⟨e, he, hg⟩ := hg
    have hs (f) (hf : f ∈ pool S z) : code f = code e :=
      (mem_pool.mp hf).2.trans (mem_pool.mp he).2.symm
    have hd (f) (hf : f ∈ pool S z) := (good_congr P (hs f hf)).mpr hg
    have hp (f) (hf : f ∈ pool S z) : pool S z = partitions S (f.1 ∪ f.2) :=
      (congrArg (pool S) (mem_pool.mp hf).2.symm).trans (pool_eq_partitions S (hd f hf).1)
    have hw (f) (hf : f ∈ pool S z) : 0 ≤ amplitude b f := by
      obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_pool.mp hf).1
      exact mul_nonneg (h.nn _ h₁) (h.nn _ h₂)
    have hi : Set.InjOn (labels a) (pool S z) := by
      rw [hp e he]
      exact h.inj e (mem_pool.mp he).1 hg
    refine (cross_square hw hi (phases_unit h.unit)
      (fun f hf => h.law f (mem_pool.mp hf).1 (hd f hf))
      (fun f hf => h.zero f (mem_pool.mp hf).1 (hd f hf))
      (fun f hf g hgf => h.balance f (mem_pool.mp hf).1 (hd f hf) g
        (by rw [← hp f hf]; exact hgf))).trans_eq ?_
    rw [mul_comm (4 : ℝ), mul_assoc, mul_sum _ _ (4 : ℝ)]
    congr 1
    refine sum_congr rfl fun f hf => ?_
    rw [escapeProb_eq, ite_eq_left (hd f hf), ite_eq_left (hd f hf), zero_add, accepted, ← hp f hf]
  push Not at hg
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    ((square_sum _ _).trans_eq ?_)
  congr 1
  refine sum_congr rfl fun e he => ?_
  rw [escapeProb_eq, ite_eq_right (hg e he), ite_eq_right (hg e he), mul_zero, mul_zero, add_zero,
    norm_smul, phases_unit h.unit, mul_one, Real.norm_eq_abs, sq_abs]

lemma Test.cost_nn (e : EdgePair V) (he : e ∈ S ×ˢ S) :
    0 ≤ (if Good P e then 0 else amplitude b e ^ 2) +
      4 * (amplitude b e ^ 2 * escapeProb S P a Q e) := by
  by_cases hg : Good P e
  · rw [escapeProb_eq, ite_eq_left hg, ite_eq_left hg, zero_add]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (outside_nn (h.law e he hg) _))
  rw [escapeProb_eq, ite_eq_right hg, ite_eq_right hg, mul_zero, mul_zero, add_zero]
  exact sq_nonneg _

variable [Fintype V] {D : ℕ}

lemma Test.estimate (hs : ∀ E ∈ S, E.card ≤ D) :
    (∑ E ∈ S, b E ^ 2) ^ 2 ≤ (2 : ℝ) ^ (2 * D) *
      ((∑ e ∈ S ×ˢ S, if Good P e then 0 else amplitude b e ^ 2) +
        4 * ∑ e ∈ S ×ˢ S, amplitude b e ^ 2 * escapeProb S P a Q e) := by
  have hm := fourth_moment S incidence injective_incidence (fun E => b E • σ (a E))
  have hf (E) : ‖b E • σ (a E)‖ ^ 2 = b E ^ 2 := by
    rw [norm_smul, h.unit, mul_one, Real.norm_eq_abs, sq_abs]
  have he (e : EdgePair V) : (b e.1 • σ (a e.1)) * (b e.2 • σ (a e.2)) =
      amplitude b e • phases σ (labels a e) := by
    simp only [amplitude, phases, labels, Complex.real_smul, Complex.ofReal_mul]
    ring
  simp only [hf, he] at hm
  refine hm.trans ?_
  rw [mul_sum _ _ (4 : ℝ), ← sum_add_distrib, ← sum_fiberwise (S ×ˢ S) code, mul_sum]
  refine sum_le_sum fun z _ => ?_
  have heq : (S ×ˢ S).filter (fun p => code p = z) = pool S z := by
    ext e
    simp only [mem_filter, mem_pool]
  change ‖∑ e ∈ S ×ˢ S with code e = z, amplitude b e • phases σ (labels a e)‖ ^ 2 ≤ _
  rw [heq]
  refine (h.coefficient z).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pool_card hs z)
    (sum_nonneg fun e he => h.cost_nn e (mem_pool.mp he).1)

/-- If the exceptional pairs have probability at most 1/(2N), with
N = 2^(2D), the good escaping pairs have probability at least 1/(8N).
This form does not divide by the total mass of the edge law. -/
theorem escape_lower (hs : ∀ E ∈ S, E.card ≤ D)
    (hbad : 2 * (2 : ℝ) ^ (2 * D) *
      (∑ e ∈ S ×ˢ S, if Good P e then 0 else amplitude b e ^ 2) ≤
      (∑ E ∈ S, b E ^ 2) ^ 2) :
    (∑ E ∈ S, b E ^ 2) ^ 2 / (8 * (2 : ℝ) ^ (2 * D)) ≤
      ∑ e ∈ S ×ˢ S, amplitude b e ^ 2 * escapeProb S P a Q e := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [hbad, h.estimate hs]

end LogRank.Inventory
