module
public import LogRank.DyadicNoise.Basic
public import LogRank.Park.Smooth
public import LogRank.Restriction

/-!
# Sparsity and hidden entropy after a binary affine restriction
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {A : Type} [Fintype A] [AddCommGroup A]

/-- A subset meeting every coset in at most one point carries at least the stated mass. -/
def Thin (μ : Law A) (U : AddSubgroup A) (δ : ℝ) : Prop :=
  ∃ s : Finset A, Set.InjOn (QuotientAddGroup.mk' U) (↑s : Set A) ∧ 1 - δ ≤ ∑ a ∈ s, μ a

/-- The two simultaneous tests on all small subspaces, with sizes measured in nats. -/
def Regular (p w : Law A) (N T : ℕ) (L : ℝ) : Prop :=
  ∀ U : AddSubgroup A, Park.size U ≤ L^100100 * log 2 →
    Thin (tilt p w N) U (1/L^10) ∧
      Park.hidden ((w.walk (topTime N)).walk T) U ≤ 1/L^11

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Recompute the generated spectral group on each restriction. -/
def freq (f : G → Bool) : AddSubgroup (AddChar G ℂ) :=
  AddSubgroup.closure (↑(support f) : Set (AddChar G ℂ))

lemma mem_freq {f : G → Bool} {s : AddChar G ℂ} (hs : s ∈ support f) : s ∈ freq f :=
  AddSubgroup.subset_closure hs

def walsh (f : G → Bool) (a : freq f) : ℝ := (coeff f a.val).re

lemma sum_freq (f : G → Bool) (u : AddChar G ℂ → ℝ)
    (h : ∀ a, a ∉ support f → u a = 0) :
    ∑ a : freq f, u a.val = ∑ a ∈ support f, u a := by
  let s := univ.filter (· ∈ freq f)
  have hs : ∀ a, a ∈ s ↔ a ∈ freq f := by simp [s]
  rw [← Finset.sum_subtype s hs]
  exact (sum_subset (show support f ⊆ s from fun a ha => (hs a).mpr (mem_freq ha))
    fun a _ ha => h a ha).symm

def spectrum (f : G → Bool) : Law (freq f) where
  mass a := ‖coeff f a.val‖ ^ 2
  nn a := sq_nonneg _
  total := by
    have hz (a : AddChar G ℂ) (ha : a ∉ support f) : ‖coeff f a‖ ^ 2 = 0 := by
      simp [not_ne_iff.mp (mt mem_support.mpr ha)]
    rw [sum_freq f _ hz, ← parseval f]
    exact sum_subset (subset_univ _) fun a _ ha => hz a ha

lemma spectrum_apply (f : G → Bool) (a : freq f) :
    spectrum f a = ‖coeff f a.val‖ ^ 2 := rfl

lemma spectrum_pos_iff (f : G → Bool) (a : freq f) :
    0 < spectrum f a ↔ a.val ∈ support f := by
  rw [spectrum_apply, sq_pos_iff, norm_ne_zero_iff, mem_support]

end LogRank.Dyadic
