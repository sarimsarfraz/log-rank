module
public import LogRank.DyadicPrice.Combine

/-! Every binary sign admits one affine restriction meeting all dyadic estimates. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {r : ℕ} {L : ℝ} {f : G → Bool}

/-- The affine copy x + ι(J) has codimension at most L^100139.
The statement includes all four dyadic conclusions, a uniform truncation
estimate and the additional quantitative bound on the trivial frequency. -/
theorem dyadic_walk (hG : ∀ a : G, a+a=0) (hr : 2 ≤ r) (hs : sparsity f ≤ r)
    (hL : 1000 ≤ L) (hl : log (2*(r:ℝ)) ≤ L) :
    ∃ (J : Type) (_ : AddCommGroup J) (_ : Fintype J) (ι : J →+ G) (x : G),
      Function.Injective ι ∧
      log (Nat.card G:ℝ) - log (Nat.card J:ℝ) ≤ L^100139 * log 2 ∧
      (let g := fun y => f (x + ι y)
       sparsity g ≤ sparsity f ∧ ∃ w : Law (freq g),
         Minimum (spectrum g) w (scales L) ⌈L^16⌉₊ (1/L^10) ∧
         Regular (spectrum g) w (scales L) ⌈L^16⌉₊ L ∧
         SignedEstimates g w (scales L) r L) := by
  have h₁ : 1 ≤ L := by linarith
  obtain ⟨ht,ht'⟩ := time_bounds h₁
  obtain ⟨J,hJ,hF,ι,x,hi,hcod,hsp,w,hm,_,hreg⟩ :=
    restrict_explicit hG hr hs hL hl (scales_pos L) (top_le h₁) ht ht'
  have hj (y : J) : y+y=0 := hi (by rw [map_add,hG,map_zero])
  exact ⟨J,hJ,hF,ι,x,hi,hcod,hsp,w,hm,hreg,signed_estimates hj hr (hsp.trans hs) hL hl hm hreg⟩

end LogRank.Dyadic
