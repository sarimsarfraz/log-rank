module
public import LogRank.ParkTwo.Step

/-! The two-observation inequality for arbitrary finite abelian groups. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Two
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem telescope (X Y : Law G) (T : ℕ) {θ ε : ℝ} (hθ : θ ≤ 1/2)
    (h : ∀ j < T, ∀ U : Law G, U.AC X → inter U (Y.walk j) ≤ θ*U.H + ε) :
    (T:ℝ)*((1/2-θ)*loss X Y - ε) ≤ inter X (Y.walk T) := by
  induction T with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul] using inter_nn X (Y.walk 0)
  | succ n ih =>
    have h₁ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h₂ := step X Y (Y.walk n) hθ (h n (Nat.lt_succ_self n))
    rw [walk_succ,Nat.cast_succ,add_mul,one_mul]
    linarith only [h₁,h₂]

end LogRank.Park.Two
namespace LogRank.Park
open Entropy Entropy.Law Heat
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Only laws supported on the input support need a one-observation bound. -/
theorem two_support (Y : Law G) (T : ℕ) (hT : 0 < T) (θ ε : ℝ) (hθ : θ < 1/2)
    (X : Law G) (h : ∀ j < T, ∀ U : Law G, U.AC X → inter U (Y.walk j) ≤ θ*U.H + ε) :
    condH (X.pair (Y.pair Y)) (fun x => (x.1+x.2.1,x.1+x.2.2)) Prod.fst ≤
      (ε + X.H/T)/(1/2-θ) := by
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have h₁ := (Two.telescope X Y T hθ.le h).trans (inter_le X (Y.walk T))
  have h₂ : (1/2-θ)*Two.loss X Y - ε ≤ X.H/T := by
    rw [le_div_iff₀ ht,mul_comm]
    exact h₁
  change Two.loss X Y ≤ _
  rw [le_div_iff₀ (sub_pos.mpr hθ)]
  linarith only [h₂]

/-- If one sum with each shorter walk loses at most a quarter of any
input entropy plus ε, two fresh observations leave at most the stated
additive error. -/
theorem two (Y : Law G) (T : ℕ) (hT : 0 < T) (ε : ℝ) (_hε : 0 ≤ ε)
    (h : ∀ j < T, ∀ X : Law G, inter X (Y.walk j) ≤ X.H/4 + ε)
    (X : Law G) :
    condH (X.pair (Y.pair Y)) (fun x => (x.1+x.2.1,x.1+x.2.2)) Prod.fst ≤
      4*ε + 4*X.H/T := by
  refine (two_support Y T hT (1/4) ε (by norm_num) X ?_).trans_eq (by ring)
  intro j hj U _
  linarith only [h j hj U]

end LogRank.Park
