module
public import LogRank.PPTSample.Select

/-!
# Simultaneous differences over independently chosen lengths
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Sample
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {k m q : X → ℕ}

def shortened (q : X → ℕ) (s : Finset X) (l : ∀ j, Length (k j)) (j : X) :=
  if j ∈ s then (l j).val - q j else (l j).val

omit [Fintype X] in
lemma short_range (hm : ∀ j, m j ≤ (3*k j+3)/4) (q : X → ℕ) (s : Finset X)
    (l : ∀ j, Length (k j)) (j : X) :
    m j - q j ≤ shortened q s l j ∧ shortened q s l j ≤ k j := by
  have hl := (hm j).trans (Length.lower (l j))
  have hu := Length.upper (l j)
  unfold shortened
  split <;> omega

lemma single (hk : ∀ j, 0 < k j) (hm : ∀ j, m j ≤ (3*k j+3)/4) (hq : ∀ j, q j ≤ m j)
    (F : (X → ℕ) → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hF : ∀ n, m - q ≤ n → n ≤ k → |F n| ≤ D)
    (s : Finset X) (j : X) (hj : j ∉ s) :
    (equiprobable (∀ i, Length (k i))).E
      (fun l => F (shortened q s l) - F (shortened q (insert j s) l)) ≤
        8*D * ((m j:ℝ)/k j) := by
  rw [coordinate j]
  refine Law.E_le_of_forall_le _ fun l _ => ?_
  let f (r : ℕ) := F (Function.update (shortened q s l) j (r + (m j - q j)))
  have hf (r : ℕ) (hr : r ≤ k j - m j + q j) : |f r| ≤ D := by
    have h₀ := hq j
    have h₁ := hm j
    refine hF _ (fun i => ?_) (fun i => ?_)
    · by_cases he : i = j
      · subst i
        simp only [Pi.sub_apply,Function.update_self]; omega
      · rw [Function.update_of_ne he]
        exact (short_range hm q s l i).1
    · by_cases he : i = j
      · subst i
        rw [Function.update_self]
        change r + (m j - q j) ≤ k j
        omega
      · rw [Function.update_of_ne he]
        exact (short_range hm q s l i).2
  have hw := window (hk j) (hm j) (hq j) f hf
  have he (a : Length (k j)) :
      F (shortened q s (Function.update l j a)) -
        F (shortened q (insert j s) (Function.update l j a)) =
      f (a.val-m j+q j) - f (a.val-m j) := by
    have h₀ := hq j
    have h₁ := (hm j).trans (Length.lower a)
    unfold f
    apply congrArg₂ (· - ·) <;> apply congrArg F <;> funext i
    · by_cases hi : i = j
      · subst i
        simp only [Function.update_self,shortened,hj,↓reduceIte]
        omega
      · simp only [shortened,Function.update_of_ne hi]
    · by_cases hi : i = j
      · subst i
        simp only [Function.update_self,shortened,mem_insert_self,↓reduceIte]
        omega
      · simp only [shortened,Function.update_of_ne hi,mem_insert,hi,false_or]
  simp only [he]
  rw [← mul_div_assoc]
  exact hw.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hq j)) (by positivity)) (Nat.cast_nonneg _))

theorem chains (hk : ∀ j, 0 < k j) (hm : ∀ j, m j ≤ (3*k j+3)/4) (hq : ∀ j, q j ≤ m j)
    (F : (X → ℕ) → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hF : ∀ n, m - q ≤ n → n ≤ k → |F n| ≤ D) :
    (equiprobable (∀ j, Length (k j))).E (fun l =>
      F (fun j => (l j).val) - F (fun j => (l j).val - q j)) ≤
        8 * D * ∑ j, (m j:ℝ) / k j := by
  let μ := equiprobable (∀ j, Length (k j))
  have h (s : Finset X) : μ.E (fun l => F (fun j => (l j).val) - F (shortened q s l)) ≤
      8 * D * ∑ j ∈ s, (m j:ℝ) / k j := by
    induction s using Finset.induction_on with
    | empty =>
      have he (l : ∀ i, Length (k i)) : shortened q ∅ l = fun j => (l j).val := by
        funext j; simp [shortened]
      simp [he]
    | @insert j s hj ih =>
      have he := single hk hm hq F hd hF s j hj
      rw [Law.E_sub] at ih he
      rw [Law.E_sub,sum_insert hj,mul_add]
      unfold μ at *
      linarith only [ih,he]
  have he (l : ∀ i, Length (k i)) : shortened q univ l = fun j => (l j).val - q j := by
    funext j; simp [shortened]
  simpa only [he] using h univ

end LogRank.PPT.Sample
