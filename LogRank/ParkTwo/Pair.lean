module
public import LogRank.ParkTwo.Noise

/-! Two independent marks and the entropy retained by adding a marked value. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Two
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
/-- Conditionally independent observations cannot both account for the
same full amount of information about an extra variable. -/
theorem two_cond (μ : Law Ω) (X B C D : Ω → G)
    (hBC : μ.push (fun t => (B t,C t)) = (μ.push B).pair (μ.push C))
    (hBD : μ.push (fun t => (B t,D t)) = (μ.push B).pair (μ.push D))
    (hBCD : μ.push (fun t => (B t,C t,D t)) =
      (μ.push B).pair ((μ.push C).pair (μ.push D))) :
    condH μ B X ≤ condH μ (fun t => (B t,C t)) X + condH μ (fun t => (B t,D t)) X := by
  have hs := submod μ (fun t => (B t,X t)) C D
  have hm : (μ.push (fun t => (B t,C t,D t))).H ≤
      (μ.push (fun t => ((B t,X t),C t,D t))).H := by
    refine H_mono μ fun _ _ _ _ he => ?_
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨he.1.1,he.2⟩
  have hc := cond_exchange μ B X C
  have hd := cond_exchange μ B X D
  rw [cond_indep μ B C hBC] at hc
  rw [cond_indep μ B D hBD] at hd
  rw [hBCD,H_pair,H_pair] at hm
  rw [chain μ (fun t => (B t,X t)) C,chain μ (fun t => (B t,X t)) D,chain μ B X] at hs
  linarith

/-- The fresh noise is independent of the whole experiment. Learning
the marked sum reveals at most what one learns from the noisy sum and
the mark separately. -/
theorem residual_add (μ : Law Ω) (X B C : Ω → G) (W : Law G)
    (hBC : μ.push (fun t => (B t,C t)) = (μ.push B).pair (μ.push C)) :
    residual μ X B W + condH μ (fun t => (B t,C t)) X - condH μ B X ≤
      residual μ X (fun t => B t+C t) W := by
  let ν := μ.pair W
  let E := fun t : Ω × G => B t.1 + t.2
  let V := fun t : Ω × G => X t.1
  let Z := fun t : Ω × G => C t.1
  have h₁ := cond_exchange ν E V Z
  have h₂ : condH ν E Z ≤ (μ.push C).H :=
    (condH_le ν E Z).trans_eq (congrArg H (push_fst μ W C))
  have h₃ : condH μ (fun t => (B t,X t)) C ≤ condH ν (fun t => (E t,V t)) Z := by
    rw [← condH_fst μ W (fun t => (B t,X t)) id C]
    refine condH_mono ν ?_ Z
    intro a b _ _ he
    simp only [E,V,Prod.mk.injEq,id_eq] at he ⊢
    rw [he.1.1,he.1.2,he.2]
    simp
  have h₄ : condH ν (fun t => (E t,Z t)) V ≤ residual μ X (fun t => B t+C t) W := by
    refine condH_mono ν ?_ V
    intro a b _ _ he
    simp only [E,Z,Prod.mk.injEq] at he
    rw [add_right_comm (B a.1),add_right_comm (B b.1),he.1,he.2]
  have h₅ := cond_exchange μ B X C
  rw [cond_indep μ B C hBC] at h₅
  change condH ν E V + _ - _ ≤ _
  linarith

/-- Average the two lower bounds, keeping the same posterior copy of
the input for both. The information lost to the two marks totals at
most the entropy left after observing that copy. -/
theorem paired (μ : Law Ω) (A B C D : Ω → G) (X Y W : Law G)
    (hA : μ.push A = X) (hB : μ.push B = X)
    (hBC : μ.push (fun t => (B t,C t)) = (μ.push B).pair (μ.push C))
    (hBD : μ.push (fun t => (B t,D t)) = (μ.push B).pair (μ.push D))
    (hBCD : μ.push (fun t => (B t,C t,D t)) =
      (μ.push B).pair ((μ.push C).pair (μ.push D)))
    (hC : μ.push (fun t => (A t,B t+C t)) = (X.pair Y).push (fun t => (t.1,t.1+t.2)))
    (hD : μ.push (fun t => (A t,B t+D t)) = (X.pair Y).push (fun t => (t.1,t.1+t.2)))
    {θ ε : ℝ} (h : ∀ U : Law G, U.AC X → inter U W ≤ θ*U.H + ε) :
    inter X W + (1/2-θ)*condH μ B A - ε ≤ inter X (Y ⊛ W) := by
  have h₁ := two_cond μ A B C D hBC hBD hBCD
  have h₂ := residual_add μ A B C W hBC
  have h₃ := residual_add μ A B D W hBD
  have h₄ := residual_lower μ A B W (hA.trans hB.symm) (θ := θ) (ε := ε)
    (by rw [hB]; exact h)
  rw [residual_sum μ A _ X Y W hC] at h₂
  rw [residual_sum μ A _ X Y W hD] at h₃
  rw [hA] at h₄
  linarith

end LogRank.Park.Two
