module

public import LogRank.Inventory.Polynomial
public import Mathlib.Data.Multiset.Powerset

/-!
# Products over partitions of a multiset

A term is recorded by the multiset of variables in its monomial.
A partition splits that multiset additively into nonempty blocks.
The maximum product of block weights is supermultiplicative even
when the factors contain some of the same variables.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance

variable {V : Type}

structure Weights (V : Type) where
  val : Multiset V → ℝ
  nn : ∀ x, 0 ≤ val x

instance : CoeFun (Weights V) (fun _ => Multiset V → ℝ) := ⟨Weights.val⟩

inductive Cost (t : Weights V) : Multiset V → ℝ → Prop where
  | nil : Cost t 0 1
  | cons {x y a} : x ≠ 0 → Cost t y a → Cost t (x + y) (t x * a)

variable {x y : Multiset V} {r s : ℝ} {t u : Weights V}

lemma Cost.cases' (h : Cost t x r) :
    x = 0 ∧ r = 1 ∨ ∃ a b v, x = a + b ∧ r = t a * v ∧ a ≠ 0 ∧ Cost t b v := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons hn hc => exact .inr ⟨_, _, _, rfl, rfl, hn, hc⟩

lemma Cost.nonneg (h : Cost t x r) : 0 ≤ r := by
  induction h with
  | nil => exact zero_le_one
  | cons _ _ ih => exact mul_nonneg (t.nn _) ih

lemma Cost.append (h : Cost t x r) (h' : Cost t y s) : Cost t (x + y) (r * s) := by
  induction h with
  | nil => simpa using h'
  | cons hn _ ih =>
    rw [add_assoc, mul_assoc]
    exact .cons hn ih

lemma Cost.mono (h : Cost t x r) (hu : ∀ a, t a ≤ u a) :
    ∃ s, Cost u x s ∧ r ≤ s := by
  induction h with
  | nil => exact ⟨1, .nil, le_rfl⟩
  | cons hn hc ih =>
    obtain ⟨s, hs, hle⟩ := ih
    exact ⟨_, .cons hn hs, mul_le_mul (hu _) hle hc.nonneg (u.nn _)⟩

lemma Cost.zero (h : Cost t 0 r) : r = 1 := by
  rcases h.cases' with h|⟨a, b, _, he, _, hn, _⟩
  · exact h.2
  exact (hn (Multiset.le_zero.mp (he.symm ▸ Multiset.le_add_right a b))).elim

variable [DecidableEq V]

def subs (x : Multiset V) : Finset (Multiset V) := x.powerset.toFinset

@[simp] lemma mem_subs : x ∈ subs y ↔ x ≤ y :=
  Multiset.mem_toFinset.trans Multiset.mem_powerset

lemma subs_card (x : Multiset V) : (subs x).card ≤ 2 ^ x.card :=
  (Multiset.toFinset_card_le _).trans_eq (Multiset.card_powerset _)

lemma exists_max_cost (t : Weights V) (x : Multiset V) :
    ∃ r, Cost t x r ∧ ∀ s, Cost t x s → s ≤ r := by
  induction hn : x.card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hx : x = 0
    · subst x
      exact ⟨1, .nil, fun _ h => h.zero.le⟩
    let S := (subs x).erase 0
    have h (a : Multiset V) (ha : a ∈ S) :
        ∃ r, Cost t (x - a) r ∧ ∀ s, Cost t (x - a) s → s ≤ r := by
      obtain ⟨ha, hax⟩ := mem_erase.mp ha
      have hc := Multiset.card_pos.mpr ha
      have he := Multiset.card_sub (mem_subs.mp hax)
      have hp := Multiset.card_pos.mpr hx
      exact ih (x - a).card (by omega) _ rfl
    choose! f hf using h
    have hs : S.Nonempty := ⟨x, mem_erase.mpr ⟨hx, mem_subs.mpr le_rfl⟩⟩
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image (fun a => t a * f a) hs
    refine ⟨t a * f a, ?_, ?_⟩
    · have h₁ := Cost.cons (mem_erase.mp ha).1 (hf a ha).1
      rwa [add_comm, Multiset.sub_add_cancel (mem_subs.mp (mem_erase.mp ha).2)] at h₁
    intro s hs
    rcases hs.cases' with hs | ⟨b, c, v, rfl, rfl, hb, hv⟩
    · exact (hx hs.1).elim
    have hm : b ∈ S := mem_erase.mpr ⟨hb, mem_subs.mpr (Multiset.le_add_right b c)⟩
    refine le_trans ?_ (hmax _ hm)
    exact mul_le_mul_of_nonneg_left ((hf b hm).2 _ (by simpa using hv)) (t.nn _)

def Weights.M (t : Weights V) (x : Multiset V) := (exists_max_cost t x).choose

lemma Weights.best (t : Weights V) (x : Multiset V) : Cost t x (t.M x) :=
  (exists_max_cost t x).choose_spec.1

lemma Cost.bound (h : Cost t x r) : r ≤ t.M x :=
  (exists_max_cost t x).choose_spec.2 _ h

lemma Weights.M_nn (t : Weights V) (x : Multiset V) : 0 ≤ t.M x := (t.best x).nonneg

@[simp] lemma Weights.M_zero (t : Weights V) : t.M 0 = 1 := (t.best 0).zero

lemma Weights.self_le (t : Weights V) (hx : x ≠ 0) : t x ≤ t.M x := by
  simpa using (Cost.cons hx (Cost.nil (t := t))).bound

lemma Weights.super (t : Weights V) (x y : Multiset V) :
    t.M x * t.M y ≤ t.M (x + y) := ((t.best x).append (t.best y)).bound

lemma Weights.M_mono (hu : ∀ a, t a ≤ u a) (x : Multiset V) : t.M x ≤ u.M x := by
  obtain ⟨_, hs, h⟩ := (t.best x).mono hu
  exact h.trans hs.bound

end LogRank.Balance
