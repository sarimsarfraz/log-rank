module
public import LogRank.SongZhang.Hadamard

/-! Depth-first expansion of the tensor recurrence.

The pending list contains the depths of unfinished factors in preorder.
A terminal factor contributes to r. At operation s among m current
factors we charge 3^s k^m, so each of the three descendant estimates
pays one third of the target bound. Stopping as soon as m exceeds h
keeps the factorial in the exponential series small. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {T : Type} [Fintype T]

namespace Expand

def pending (l : ℕ) : List ℕ → Prop
  | [] => True
  | i::js => js.length + 2*i ≤ 2*l ∧ pending l js

def factors (N : ℕ → Mat T) (r : ℕ) : List ℕ → Mat T
  | [] => pwr (N 0) r
  | i::js => N i ⊙ factors N r js

omit [Fintype T] in
lemma next_terminal (N : ℕ → Mat T) (r : ℕ) (js : List ℕ) :
    N 0 ⊙ factors N r js = factors N (r+1) js := by
  induction js with
  | nil => rw [factors,factors,pwr_add,pwr_one,hadamard_comm]
  | cons i js ih =>
    rw [factors,factors,← hadamard_assoc,hadamard_comm (N 0),hadamard_assoc,ih]

omit [Fintype T] in
lemma double (A : Mat T) : pwr A 2 = A ⊙ A := by
  ext
  rw [pwr_apply,sq,hadamard_apply]

omit [Fintype T] in
lemma triple (A : Mat T) : pwr A 3 = A ⊙ A ⊙ A := by
  ext
  rw [pwr_apply,hadamard_apply,hadamard_apply,pow_succ,sq]

structure Sequence (N : ℕ → Mat T) (P k : ℝ) : Prop where
  hk : 1 ≤ k
  hp : 1 ≤ P
  psd : ∀ j, (N j).PosSemidef
  bound : ∀ j, Dom (N j) (P • N 0)
  expand : ∀ j, Dom (N (j+1)) (N 0 + (k • pwr (N j) 2 + k^2 • pwr (N j) 3))

namespace Sequence
variable {N : ℕ → Mat T} {P k : ℝ} (e : Sequence N P k)
include e

lemma positive (r : ℕ) (js : List ℕ) : (factors N r js).PosSemidef := by
  induction js with
  | nil => rw [factors]; exact pwr_psd (e.psd 0) _
  | cons i js ih => rw [factors]; exact pair_psd (e.psd _) ih

lemma coarse (r : ℕ) (js : List ℕ) :
    Dom (factors N r js) (P^js.length • pwr (N 0) (r+js.length)) := by
  induction js with
  | nil =>
    rw [factors,List.length_nil,Nat.add_zero,pow_zero,one_smul]
    exact Dom.refl _
  | cons i js ih =>
    have h₁ := (e.bound i).pair_right (e.positive r js)
    have h₂ := ih.pair_left ((e.psd 0).smul (zero_le_one.trans e.hp))
    rw [factors,List.length_cons,← Nat.add_assoc,pwr_add,pwr_one,
      hadamard_comm (pwr _ _),pow_succ,mul_smul]
    simpa only [smul_hadamard,hadamard_smul] using h₁.trans h₂

lemma recurrence (i r : ℕ) (js : List ℕ) (v : T → ℝ) :
    quad (factors N r ((i+1)::js)) v ≤
      quad (factors N (r+1) js) v +
      (k * quad (factors N r (i::i::js)) v +
        k^2 * quad (factors N r (i::i::i::js)) v) := by
  have h := (e.expand i).pair_right (e.positive r js) v
  rw [add_hadamard,add_hadamard,next_terminal,smul_hadamard,smul_hadamard,double,triple,
    hadamard_assoc,hadamard_assoc,hadamard_assoc,quad_plus,quad_plus,quad_smul,quad_smul] at h
  exact h

lemma finish {r s h : ℕ} {js : List ℕ} {t : ℝ} (v : T → ℝ)
    (hs : s ≤ 2*(r+js.length)) (hm : r+js.length ≤ h+2)
    (hp : P^js.length ≤ 8^(r+js.length)) (ht : 128*k*((h:ℝ)+2) ≤ t) :
    (3:ℝ)^s * k^(r+js.length) * quad (factors N r js) v ≤ quad (box (N 0) t) v := by
  let m := r + js.length
  have hk := zero_le_one.trans e.hk
  have ht0 : 0 ≤ t := (show 0 ≤ 128*k*((h:ℝ)+2) by positivity).trans ht
  have ht' : 128*k*(m:ℝ) ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht
    exact_mod_cast hm
  have hc : 3^s * k^m * P^js.length ≤ coeff t m := by
    have h₁ : 3^(2*m) * k^m * (8:ℝ)^m = (72*k)^m := by
      rw [pow_mul,← mul_pow,← mul_pow]
      congr 1
      ring
    have h₂ : 3^s * k^m * P^js.length ≤ 3^(2*m) * k^m * 8^m :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity))
        hp (pow_nonneg (zero_le_one.trans e.hp) _) (by positivity)
    refine h₂.trans ?_
    rw [h₁,coeff,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (72*k)^m * (m:ℝ)^m := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.factorial_le_pow m) (by positivity)
      _ ≤ t^m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity)
          (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ht') m
  have h₁ := e.coarse r js v
  rw [quad_smul] at h₁
  have h₂ := box_single (e.psd 0) ht0 m v
  rw [quad_smul] at h₂
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc (quad_nonneg (pwr_psd (e.psd _) _) _)).trans h₂

lemma dfs {l h : ℕ} {t : ℝ} (hp : P^(2*l+1) ≤ 8^h)
    (ht : 128*k*((h:ℝ)+2) ≤ t) (v : T → ℝ)
    (fuel r s : ℕ) (js : List ℕ) (hpending : pending l js)
    (hl : s + js.length ≤ 2*(r+js.length)) (hm : r + js.length ≤ h+2)
    (hf : s + fuel = 2*(h+2)) :
    (3:ℝ)^s * k^(r+js.length) * quad (factors N r js) v ≤ quad (box (N 0) t) v := by
  induction fuel generalizing r s js with
  | zero =>
    apply e.finish v (by omega) hm _ ht
    have hz : js.length = 0 := by omega
    rw [hz,pow_zero]
    exact one_le_pow₀ (by norm_num)
  | succ fuel ih =>
    cases js with
    | nil =>
      exact e.finish v (by omega) hm (by
        rw [List.length_nil,pow_zero]; exact one_le_pow₀ (by norm_num)) ht
    | cons i js =>
      rw [pending] at hpending
      simp only [List.length_cons] at hl hm ⊢
      by_cases he : h ≤ r + (js.length+1)
      · refine e.finish (js := i::js) v (by simp; omega) hm ?_ ht
        rw [List.length_cons]
        exact (pow_le_pow_right₀ e.hp (by omega : js.length+1 ≤ 2*l+1)).trans
          (hp.trans (pow_le_pow_right₀ (by norm_num) he))
      have h₁ := ih (r+1) (s+1) js hpending.2 (by omega) (by omega) (by omega)
      rw [show r+1+js.length = r+(js.length+1) by omega,pow_succ] at h₁
      have hk := zero_le_one.trans e.hk
      cases i with
      | zero =>
        rw [factors,next_terminal]
        refine le_trans ?_ h₁
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
            (by positivity) (by norm_num : (1:ℝ) ≤ 3)) (by positivity))
          (quad_nonneg (e.positive _ _) _)
      | succ i =>
        have hd : pending l (i::i::js) := by
          rw [pending,pending,List.length_cons]
          exact ⟨by omega,by omega,hpending.2⟩
        have hd' : pending l (i::i::i::js) := by
          rw [pending,List.length_cons,List.length_cons]
          exact ⟨by omega,hd⟩
        have h₂ := ih r (s+1) _ hd (by simp; omega) (by simp; omega) (by omega)
        have h₃ := ih r (s+1) _ hd' (by simp; omega) (by simp; omega) (by omega)
        simp only [List.length_cons,← Nat.add_assoc] at h₂ h₃
        rw [show r+js.length+1+1 = r+(js.length+1)+1 by omega,pow_succ,pow_succ] at h₂
        rw [show r+js.length+1+1+1 = r+(js.length+1)+1+1 by omega,
          pow_succ,pow_succ,pow_succ _ (r+(js.length+1))] at h₃
        refine (mul_le_mul_of_nonneg_left (e.recurrence i r js v) (by positivity)).trans ?_
        linarith only [h₁,h₂,h₃]

theorem expansion {l h : ℕ} {t : ℝ} (hp : P^(2*l+1) ≤ 8^h)
    (ht : 128*k*((h:ℝ)+2) ≤ t) : Dom (N l) (box (N 0) t) := by
  intro v
  have h₁ := e.dfs hp ht v (2*(h+2)) 0 0 [l]
    (by simp [pending]) (by simp) (by simp) (by simp)
  have eq : factors N 0 [l] = N l := by
    ext i j
    rw [factors,factors,hadamard_apply,pwr_apply,pow_zero,mul_one]
  simp only [eq,pow_zero,List.length_cons,List.length_nil,Nat.zero_add,pow_one,one_mul] at h₁
  exact le_trans (le_mul_of_one_le_left (quad_nonneg (e.psd _) _) e.hk) h₁

end Sequence
end Expand
end LogRank.SongZhang.Gram
