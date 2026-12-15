module
public import LogRank.Ordered

/-! Saving one logarithm per induction step after the first. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}


/-- A second bound. The factor d below is needed only once. -/
def refined (d k : ℕ) : ℕ :=
  (8192*d^2)^(k-1) * (k-1).factorial * d

lemma refined_pair (d : ℕ) : refined d 2 = bill d 2 := by
  simp [refined,bill,pow_succ, mul_assoc]

lemma refined_next (hk : 2 ≤ k) :
    refined d k = 8192*d^2*(k-1)*refined d (k-1) := by
  unfold refined
  conv_lhs =>
    rw [show k-1 = (k-1-1)+1 by omega, Nat.factorial_succ, pow_succ]
  rw [show (k-1-1)+1 = k-1 by omega]
  ring

lemma refined_lower (hk : 2 ≤ k) : 8192*d^3 ≤ refined d k := by
  have hh := Nat.le_self_pow (by omega : k-1 ≠ 0) (8192*d^2)
  rw [show 8192*d^3 = 8192*d^2*d by ring]
  exact Nat.mul_le_mul_right d (hh.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)))

lemma refined_direct (hd : size m c ≤ d) (hk : d < k) : m*c ≤ refined d k := by
  have hc : c ≤ d := by unfold size at hd; omega
  have hp := (size_pos m c).trans hd
  have hh := time_bound hd
  have h₂ : 2 ≤ 8192*d^2 := by
    have hsq := Nat.one_le_pow 2 _ hp
    omega
  calc
    _ ≤ 2^d*d := Nat.mul_le_mul (by omega) hc
    _ ≤ (8192*d^2)^(k-1)*d := by
      apply Nat.mul_le_mul_right
      exact (Nat.pow_le_pow_left h₂ d).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ _ := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

lemma buffer_fine (hk : 1 ≤ k) (hkd : k ≤ d) : buffer k d ≤ 75*k*d^3 := by
  have hd : 1 ≤ d := by omega
  have h₁ := Nat.mul_le_mul hk (Nat.one_le_pow 2 _ hd)
  have h₂ : 20*k^2*d+4 ≤ 24*k*d^2 := by
    have h' := Nat.mul_le_mul_left (k*d) hkd
    linarith only [h',h₁]
  have h₃ := Nat.mul_le_mul h₂ (show d+2 ≤ 3*d by omega)
  have h₄ := Nat.mul_le_mul hk (Nat.one_le_pow 3 _ hd)
  unfold buffer detectorBits
  linarith only [h₃,h₄]

lemma price_fine (hk : 1 ≤ k) (hkd : k ≤ d) (hD : 8192*d^3 ≤ D) :
    price k d D ≤ 2*k*D := by
  have h₁ := buffer_fine hk hkd
  have h₂ := Nat.mul_le_mul_left k (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) d)
  have h₃ := Nat.mul_le_mul_left k hD
  unfold price
  linarith only [h₁,h₂,h₃,Nat.zero_le (k*d^3)]

lemma refined_le_bill (hk : 2 ≤ k) (hkd : k ≤ d+1) : refined d k ≤ bill d k := by
  have hf : (k-1).factorial*d ≤ d^(k-1) := by
    have aux (i : ℕ) (hi : i+1 ≤ d) : (i+1).factorial ≤ d^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.factorial_succ,pow_succ']
        exact Nat.mul_le_mul hi (ih (by omega))
    have h₂ : (k-1).factorial ≤ d^(k-1-1) := by
      simpa only [show k-1-1+1 = k-1 by omega] using aux (k-1-1) (by omega)
    rw [← show k-1-1+1 = k-1 by omega, pow_succ]
    rw [show k-1-1+1 = k-1 by omega]
    exact Nat.mul_le_mul_right _ h₂
  unfold refined bill
  rw [mul_assoc,show 8192*d^3 = 8192*d^2*d by ring,mul_pow (8192*d^2) d]
  exact Nat.mul_le_mul_left _ hf

lemma refined_high (hk : 3 ≤ k) (hkd : k ≤ d) :
    102*d*((2*d+3)*price k d (refined d (k-1))+d) ≤ refined d k := by
  have hd : 1 ≤ d := by omega
  let D := refined d (k-1)
  have hD : 8192*d^3 ≤ D := refined_lower (by omega)
  have h₁ := price_fine (by omega) hkd hD
  have h₂ : 1 ≤ D := by have : 1 ≤ d^3 := Nat.one_le_pow _ _ hd; omega
  have h₃ : d ≤ k*D*d := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) h₂)
  have h₄ := Nat.mul_le_mul (show 2*d+3 ≤ 5*d by omega) h₁
  have h₅ := Nat.mul_le_mul_left (102*d) (Nat.add_le_add h₄ h₃)
  have h₆ := Nat.mul_le_mul_right (d^2*D) (show k ≤ 2*(k-1) by omega)
  rw [refined_next (by omega : 2 ≤ k)]
  exact h₅.trans (by change _ ≤ 8192*d^2*(k-1)*D; linarith only [h₆,Nat.zero_le ((k-1)*d^2*D)])

variable [Fintype X] [Fintype Y] [Module ℝ E]

theorem improved (hw : Rules w s m d) (hs : VectorSteps s m c) (hd : size m c ≤ d)
    (hk : 1 ≤ k) : Lower w s m (k+1) (refined d k) :=
  recurrence (by rw [refined_pair]; exact bill_pair ((size_pos m c).trans hd))
    (fun _ => refined_high) (fun _ => refined_direct hd) hw hs hd hk

theorem refined_protocol (hw : Rules w s m (size m c)) (hs : VectorSteps s m c)
    (h₀ : ∀ x y, s 0 x y = 0) (hk : 1 ≤ k) (hq : Quiet w s (k+1) 0 m univ univ) :
    BobProtocol (s m) (refined (size m c) k) := by
  have hh := (improved hw hs le_rfl hk 0 m (Nat.zero_le _) le_rfl univ univ hq).univ
  have he : delta s 0 m = s m := by funext x y; simp [delta,h₀]
  rwa [he] at hh

theorem improved_displacement (hs : VectorSteps s m c) (hl : l ≤ r) (hr : r ≤ m)
    (hh : ∀ x ∈ S, ∀ y ∈ T, (heights s l r x y).card ≤ k) :
    BobOn (delta s l r) S T (refined (size m c) k) := by
  have hq : Quiet (distinct E) s (max 1 k+1) l r S T :=
    quiet_iff.mpr (fun x hx y hy => (hh x hx y hy).trans (le_max_right _ _))
  have h := improved (distinct_rules hs le_rfl) hs le_rfl
    (le_max_left 1 k) l r hl hr S T hq
  unfold refined at h
  rwa [show max 1 k-1 = k-1 by omega] at h

theorem improved_sums (hs : VectorSteps s m c) (h₀ : ∀ x y, s 0 x y = 0)
    (hh : VectorHeights s m k) :
    BobProtocol (s m) ((8192*(Nat.clog 2 (2+m)+c)^2)^(k-1) *
      (k-1).factorial * (Nat.clog 2 (2+m)+c)) := by
  have h := (improved_displacement hs (Nat.zero_le _) le_rfl (S := univ) (T := univ)
    (k := k) (fun x _ y _ => hh x y)).univ
  have he : delta s 0 m = s m := by funext x y; simp [delta,h₀]
  rwa [he] at h

end LogRank.Ordered
