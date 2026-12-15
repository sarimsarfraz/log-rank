module
public import LogRank.ParkWalk.Common

/-! A bound on the total loss over all dyadic steps in a single quotient. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma proj_walk (p : Law G) (U : AddSubgroup G) (n : ℕ) :
    proj U (p.walk n) = (proj U p).walk n := by
  induction n with
  | zero =>
    rw [walk_zero,walk_zero,proj]
    apply ext_E
    intro f
    rw [E_push,atom_E,atom_E,map_zero]
  | succ n ih => rw [walk_succ,walk_succ,proj_conv,ih]

lemma walk_double (p : Law G) (n : ℕ) :
    p.walk (2^(n+1)) = p.walk (2^n) ⊛ p.walk (2^n) := by
  rw [pow_succ,mul_two,walk_add]

/-- Bounds the loss additively, also when the coefficient exceeds one. -/
lemma dyadic_loss (hb : ∀ x : G, x+x=0) (p : Law G) {r : ℝ}
    (hr : 0 < r) (n : ℕ)
    (hs : ∀ i < n, ∀ W : AddSubgroup G, hidden (p.walk (2^i)) W ≤ r*size W) :
    ((2:ℝ)^n*p.H - (p.walk (2^n)).H) * log (1/r)
      ≤ (149/2)*n*log 2*(2:ℝ)^n*p.H := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have hk := rigidity hb _ hr (hs n (Nat.lt_succ_self n))
    have bound := p.H_walk_le (2^n)
    push_cast at bound
    have hh := mul_le_mul_of_nonneg_left bound (show 0 ≤ 149 * log 2 by positivity)
    rw [inter] at hk
    rw [walk_double,Nat.cast_succ,pow_succ (2:ℝ)]
    linarith only [hi,hk,hh]

lemma many_copies (p w : Law G) (m : ℕ) :
    (p.walk m ⊛ w).H - w.H ≤ m * ((p ⊛ w).H - w.H) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have h := H_conv_increment p w (p.walk n)
    rw [conv_comm w] at h
    rw [walk_succ,conv_assoc,Nat.cast_succ]
    linarith only [ih,h]

lemma inter_walk (p w : Law G) (m : ℕ) :
    (m:ℝ) * inter p w ≤ m*p.H - (p.walk m).H + w.H := by
  have h := H_conv_ge w (p.walk m)
  rw [conv_comm] at h
  unfold inter
  linarith only [many_copies p w m,h]

end LogRank.Park
