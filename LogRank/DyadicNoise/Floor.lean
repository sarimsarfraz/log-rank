module
public import LogRank.DyadicNoise.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Uniform positivity of finite sublevel sets

A positive lower bound on one coordinate propagates in every generating
direction because its negative log costs divergence plus entropy.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N T : ℕ} {ε B : ℝ}

lemma logZ_letter (p w : Law G) (N : ℕ) {a : G} (ha : 0 < p a) :
    log (p a) + price w N a ≤ log (Z p w N) := by
  have hb := single_le_sum (f := fun x => p x * exp (price w N x))
    (fun x _ => mul_nonneg (p.nn x) (exp_pos _).le) (mem_univ a)
  have hl := log_le_log (mul_pos ha (exp_pos _)) hb
  rw [log_mul ha.ne' (exp_pos _).ne', log_exp] at hl
  exact hl

lemma price_cap (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (he : 0 ≤ ε)
    (hb : potential p w N T ε ≤ B) {a : G} (ha : 0 < p a) :
    D w a ≤ (N : ℝ) * (B - log (p a)) := by
  apply (D_le_mul_price hw hn a).trans
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold potential at hb
  linarith [logZ_letter p w N ha, fee_nonneg w N T he]

lemma translate_log (w : Law G) (a z : G) :
    w z * (-log (w (z+a))) ≤ D w a + log (Fintype.card G : ℝ) := by
  have h := w.H_le_log_card univ (fun x _ => mem_univ _)
  rw [card_univ] at h
  calc
    _ ≤ w.E (fun x => -log (w (x+a))) := single_le_sum
      (f := fun x => w x * (-log (w (x+a))))
      (fun x _ => mul_nonneg (w.nn _) (neg_nonneg.mpr (log_nonpos (w.nn _) (w.le_one _))))
      (mem_univ z)
    _ ≤ _ := by rw [E_neg, D_eq, E_sub, E_log]; linarith

/-- An additive direction along which a uniform lower mass propagates. -/
def Propagates (s : Set (Law G)) (a : G) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ w ∈ s, ∀ z, δ ≤ w z → η ≤ w (z+a)

variable {s : Set (Law G)} {a b : G}

lemma Propagates.zero (s : Set (Law G)) : Propagates s 0 :=
  fun δ hd => ⟨δ, hd, fun _ _ z h => by rwa [add_zero]⟩

lemma Propagates.add (ha : Propagates s a) (hb : Propagates s b) : Propagates s (a+b) := by
  intro δ hd
  obtain ⟨η,hη,he⟩ := ha δ hd
  obtain ⟨ξ,hξ,hf⟩ := hb η hη
  refine ⟨ξ, hξ, fun w hw z hz => ?_⟩
  rw [← add_assoc]
  exact hf _ hw _ (he _ hw _ hz)

lemma Propagates.neg (ha : Propagates s a) : Propagates s (-a) := by
  have hm (n : ℕ) : Propagates s (n • a) := by
    induction n with
    | zero => rw [zero_smul]; exact Propagates.zero _
    | succ n ih => rw [succ_nsmul]; exact ih.add ha
  have hn : -a = (addOrderOf a - 1) • a := by
    apply neg_eq_of_add_eq_zero_left
    rw [← succ_nsmul, Nat.sub_add_cancel (addOrderOf_pos a), addOrderOf_nsmul_eq_zero]
  rw [hn]
  exact hm _

def level (p : Law G) (N T : ℕ) (ε B : ℝ) : Set (Law G) :=
  {w | (∀ x, 0 < w x) ∧ potential p w N T ε ≤ B}

lemma propagates_letter (hn : 1 ≤ N) (he : 0 ≤ ε) (ha : 0 < p a) :
    Propagates (level p N T ε B) a := by
  intro δ hd
  let C := (N : ℝ) * (B - log (p a)) + log (Fintype.card G : ℝ)
  refine ⟨exp (-C / δ), exp_pos _, ?_⟩
  rintro w ⟨hw,hb⟩ z hz
  have hm : δ * (-log (w (z+a))) ≤ C :=
    (mul_le_mul_of_nonneg_right hz (neg_nonneg.mpr (log_nonpos (w.nn _) (w.le_one _)))).trans
      ((translate_log w a z).trans (add_le_add_left (price_cap hw hn he hb ha) _))
  rw [← log_le_log_iff (exp_pos _) (hw _), log_exp, div_le_iff₀ hd]
  linarith

lemma propagates_all (hg : Generates p) (hn : 1 ≤ N) (he : 0 ≤ ε) (a : G) :
    Propagates (level p N T ε B) a := by
  have ha : a ∈ AddSubgroup.closure {x | 0 < p x} := by rw [hg]; trivial
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact propagates_letter hn he hx
  | zero => exact Propagates.zero _
  | add x y _ _ hx hy => exact hx.add hy
  | neg x _ hx => exact hx.neg

lemma coordinate_big (w : Law G) : ∃ z, 1 / (Fintype.card G : ℝ) ≤ w z := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x)
  rw [w.total, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel (by positivity)] at hh
  exact lt_irrefl _ hh

theorem level_floor (hg : Generates p) (hn : 1 ≤ N) (he : 0 ≤ ε) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ level p N T ε B, ∀ x, δ ≤ w x := by
  choose η hη hp using fun a => propagates_all (T := T) (B := B) hg hn he a
    (1 / Fintype.card G) (by positivity)
  obtain ⟨b, _, hb⟩ := univ.exists_min_image η univ_nonempty
  refine ⟨η b, hη b, ?_⟩
  intro w hw x
  obtain ⟨z,hz⟩ := coordinate_big w
  apply (hb (x-z) (mem_univ _)).trans
  simpa using hp (x-z) _ hw z hz

end LogRank.Dyadic
