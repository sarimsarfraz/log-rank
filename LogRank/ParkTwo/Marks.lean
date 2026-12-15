module
public import LogRank.ParkTwo.MarkedSum

/-! Two noisy marks on an arbitrarily coupled sum, including common side information. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The two-mark inequality in terms of the entropy loss from one sum.
The remaining observation of the input sum uses the doubled noise. -/
theorem two_marks (hb : ∀ x : G, x+x = 0) (μ : Law Ω) (A B : Ω → G) (Y : Law G) :
    inter (μ.push A) Y + inter (μ.push B) Y ≤
      ((μ.push A).H + (μ.push B).H - (μ.push (fun t => (A t,B t))).H) +
      condH (μ.pair (Y.pair Y))
        (fun t => (A t.1+B t.1,A t.1+t.2.1,A t.1+t.2.2)) (fun t => A t.1) +
      inter (μ.push (fun t => A t+B t)) (Y ⊛ Y) := by
  have hc := Two.marked_chain μ A B Y
  rw [Two.translate_marks hb] at hc
  have hm := Two.marked_sum μ A B Y
  have hs := Two.marked_subadd μ A B Y
  unfold Two.marks Two.both at hc
  unfold Two.both at hm
  unfold inter at hm ⊢
  linarith

/-- Apply the conditional two-observation estimate to the first input
given the sum. The hypotheses need only hold on the first input support. -/
theorem two_marks_support (hb : ∀ x : G, x+x = 0) (μ : Law Ω) (A B : Ω → G)
    (Y : Law G) (T : ℕ) (hT : 0 < T) (θ ε : ℝ) (hθ : θ < 1/2)
    (h : ∀ j < T, ∀ U : Law G, U.AC (μ.push A) → inter U (Y.walk j) ≤ θ*U.H + ε) :
    inter (μ.push A) Y + inter (μ.push B) Y ≤
      ((μ.push A).H + (μ.push B).H - (μ.push (fun t => (A t,B t))).H) +
      (ε + condH μ (fun t => A t+B t) A/T)/(1/2-θ) +
      inter (μ.push (fun t => A t+B t)) (Y ⊛ Y) := by
  exact (two_marks hb μ A B Y).trans (add_le_add (add_le_add le_rfl
    (two_conditional μ (fun t => A t+B t) A Y T hT θ ε hθ h)) le_rfl)

end LogRank.Park
