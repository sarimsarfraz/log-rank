module
public import LogRank.PPTSample.Basic

/-!
# Counting the fraction of doubled samples with distinct underlying sites
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Sample
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

def ratio (s r : ℕ) : ℝ :=
  ((s.descFactorial r:ℝ) * 2^r) / ((2*s).descFactorial r:ℝ)

lemma ratio_nonneg (s r : ℕ) : 0 ≤ ratio s r := by unfold ratio; positivity

lemma ratio_step {s r : ℕ} (hr : r < s) :
    ratio s (r+1) = (1 - (r:ℝ)/(2*s-r)) * ratio s r := by
  have h : (r:ℝ) < s := by exact_mod_cast hr
  have h₁ : 0 < 2*(s:ℝ)-r := by linarith
  rw [ratio,ratio,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub hr.le,Nat.cast_sub (show r ≤ 2*s by omega),
    Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  rw [← div_self h₁.ne', ← sub_div, div_mul_div_comm]
  ring

lemma ratio_bound {s r : ℕ} (hs : 0 < s) (hr : r ≤ s) :
    ratio s r ≤ 1 ∧ 2 * (1 - ratio s r) ≤ (r:ℝ)^2 / s := by
  induction r with
  | zero => simp [ratio]
  | succ r ih =>
    have h : (r:ℝ) < s := by exact_mod_cast (show r < s by omega)
    have h₁ : 0 < 2*(s:ℝ)-r := by linarith
    have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
    have hd : 0 ≤ (r:ℝ)/(2*s-r) := by positivity
    have hd' : (r:ℝ)/(2*s-r) ≤ r / (s:ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs' (by linarith)
    obtain ⟨h₂,h₃⟩ := ih (by omega)
    rw [ratio_step (show r < s by omega),Nat.cast_succ]
    constructor
    · exact (mul_le_of_le_one_left (ratio_nonneg _ _) (sub_le_self _ hd)).trans h₂
    have hm := (mul_le_of_le_one_right hd h₂).trans hd'
    calc
      _ ≤ (r:ℝ)^2 / s + 2*(r / (s:ℝ)) := by linarith only [hm,h₃]
      _ ≤ _ := by field_simp; nlinarith

lemma product_bound {X : Type} (T : Finset X) (f : X → ℝ) (h : ∀ x, 0 ≤ f x)
    (h' : ∀ x, f x ≤ 1) :
    2 * (1 - ∏ x ∈ T, f x) ≤ ∑ x ∈ T, 2*(1 - f x) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hh : ∏ x ∈ T, f x ≤ 1 := prod_le_one₀ (fun x _ => h x) (fun x _ => h' x)
    rw [prod_insert hi,sum_insert hi]
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (h' i)) (sub_nonneg.mpr hh)]

end LogRank.PPT.Sample
