module
public import LogRank.PermNormalizer.Outer

/-! Collecting the size estimates for primitive permutation groups. -/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}

lemma budget_ge (r : ℕ) (hb : 1 ≤ B) : B ≤ primitiveBudget r B := by
  let t := 1 + B + log (r:ℝ)
  have h₁ : B ≤ t := by unfold t; linarith [log_natCast_nonneg r]
  have h₂ : t ≤ t^5 := le_self_pow₀ (hb.trans h₁) (by decide)
  change B ≤ 10^5 * t^5
  linarith

lemma small_cost (hb : 1 ≤ B) {v : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ 4 * log (r:ℝ) * B) :
    log (r:ℝ) + 2*v^2 ≤ primitiveBudget r B := by
  let t := 1+B+log (r:ℝ)
  have h₀ := log_natCast_nonneg r
  have h₁ : 1 ≤ t := by unfold t; linarith
  have h₂ : t^4 ≤ t^5 := pow_le_pow_right₀ h₁ (by decide)
  have h₃ : log (r:ℝ) ≤ t := by unfold t; linarith
  have h₄ : B ≤ t := by unfold t; linarith
  have h₅ : v ≤ 4*t*t := hv'.trans (by gcongr)
  have h₆ := pow_le_pow_left₀ hv h₅ 2
  change _ ≤ 10^5*t^5
  linarith [le_self_pow₀ h₁ (by decide : (5:ℕ) ≠ 0)]

lemma large_cost (hb : 1 ≤ B) {v : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ 4 * log (r:ℝ)) :
    log (r:ℝ) + (v^2 + 2*v) ≤ primitiveBudget r B := by
  let t := 1+B+log (r:ℝ)
  have h₀ := log_natCast_nonneg r
  have h₁ : 1 ≤ t := by unfold t; linarith
  have h₂ : t^2 ≤ t^5 := pow_le_pow_right₀ h₁ (by decide)
  have h₃ : log (r:ℝ) ≤ t := by unfold t; linarith
  have h₄ : v ≤ 4*t := by linarith
  have h₅ := pow_le_pow_left₀ hv h₄ 2
  change _ ≤ 10^5*t^5
  linarith [le_self_pow₀ h₁ (by decide : (5:ℕ) ≠ 0)]

variable [Finite D] [Fintype α] [Nonempty α] [MulAction D α] [FaithfulSMul D α]
  {N : Subgroup D} [N.Normal] [IsPretransitive N α] (hn : Fintype.card α ≤ r)
include hn

lemma log_degree : log (Nat.card α:ℝ) ≤ log (r:ℝ) := by
  rw [Nat.card_eq_fintype_card]
  exact log_nat_mono Fintype.card_pos hn

omit [N.Normal] in
lemma log_center : log (Nat.card (centralizer (N : Set D)):ℝ) ≤ log (r:ℝ) :=
  (log_nat_mono Nat.card_pos (center_free (α := α) N)).trans (log_degree hn)

/-- A transitive normal subgroup of sufficiently small order controls
the order of the whole group through its conjugation action. -/
lemma log_order (hb : 1 ≤ B)
    (hs : log (Nat.card N:ℝ) ≤ 4 * log (r:ℝ) * B) :
    log (Nat.card D:ℝ) ≤ primitiveBudget r B := by
  let C := centralizer (N : Set D)
  rw [← C.card_mul_index,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr index_pos.ne')]
  exact (add_le_add (log_center (N := N) hn) (centralizer_bound_normal N)).trans
    (small_cost hb (log_natCast_nonneg _) hs)

end LogRank.PermNormalizer
