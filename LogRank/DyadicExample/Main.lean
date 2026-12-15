module
public import LogRank.DyadicExample.Gap

/-! Full support and dyadic averaging alone imply neither crossed-kernel hypothesis. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Example
open Entropy Entropy.Law Finset Real
open scoped Classical
open Park

variable {N : ℕ}

theorem no_sandwich (hn : 1 ≤ N) : ¬ SplitSandwich law law N := by
  intro hs
  have h := (hs t 0 x (positive _) (positive _) (positive _) (positive _)).2
  rw [sub,tx] at h
  exact (above_one hn).not_ge h

theorem no_negative (hn : 1 ≤ N) : ¬ NegativeType (price law N) :=
  fun h => no_sandwich hn (h.tests binary law).2

def contrast (z : Plane) : ℝ := if z = 0 then 1 else if z = y then -1 else 0

theorem no_positive (hn : 1 ≤ N) : ¬ KernelPositive law law N := by
  intro hs
  have h := hs x (by decide) contrast (fun a _ => ⟨positive _,positive _⟩)
  have h₀ : contrast 0 = 1 := by simp [contrast]
  have hx : contrast x = 0 := by norm_num [contrast,x,y,Prod.ext_iff]
  have hy : contrast y = -1 := by norm_num [contrast,y,Prod.ext_iff]
  have ht : contrast t = 0 := by norm_num [contrast,t,y,Prod.ext_iff]
  have hk : k law N x 0 = 1 := by simp [k]
  simp only [sum_plane,h₀,hx,hy,ht,zero_add,add_zero,binary,hk,mul_zero,zero_mul] at h
  nlinarith only [h,above_one hn]

/-- A single fixed law on four points works simultaneously for every N ≥ 1.
No minimization or subgroup regularity is asserted of this law. -/
theorem counterexample :
    ∃ w : Law Plane, (∀ z, 0 < w z) ∧ ∀ n : ℕ, 1 ≤ n →
      1 < k w n x y ∧ ¬ NegativeType (price w n) ∧
        ¬ KernelPositive w w n ∧ ¬ SplitSandwich w w n :=
  ⟨law,positive,fun _ hn =>
    ⟨above_one hn,no_negative hn,no_positive hn,no_sandwich hn⟩⟩

end LogRank.Dyadic.Example
