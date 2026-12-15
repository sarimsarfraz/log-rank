module
public import LogRank.ParkTwo.Pair

/-! Coupling two noisy observations with a posterior copy of the whole experiment. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Two
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

def observation (t : G × G × G) := (t.1+t.2.1,t.1+t.2.2)

def loss (X Y : Law G) := condH (X.pair (Y.pair Y)) observation Prod.fst

omit [Fintype A] in
theorem shared (μ : Law Ω) (F : Ω → A) (B C : Ω → G)
    (h : ∀ x y, F x = F y → B x+C x = B y+C y)
    (X Y : Law G) (he : μ.push (fun x => (B x,C x)) = X.pair Y) :
    (copies μ F).push (fun t => (B t.1,B t.2+C t.2)) =
      (X.pair Y).push (fun t => (t.1,t.1+t.2)) := by
  rw [← he,push_comp]
  refine Eq.trans ?_ (copies_fst μ F (fun x => (B x,B x+C x)))
  apply ext_E
  intro f
  rw [E_push,E_push]
  exact (copies μ F).E_congr fun t ht => by rw [h _ _ (copies_pos μ F ht).2.2]

theorem step (X Y W : Law G) {θ ε : ℝ} (hθ : θ ≤ 1/2)
    (h : ∀ U : Law G, U.AC X → inter U W ≤ θ*U.H + ε) :
    inter X W + (1/2-θ)*loss X Y - ε ≤ inter X (Y ⊛ W) := by
  let M := G × G × G
  let μ := X.pair (Y.pair Y)
  let ν := copies μ observation
  let A := fun t : M × M => t.1.1
  let B := fun t : M × M => t.2.1
  let C := fun t : M × M => t.2.2.1
  let D := fun t : M × M => t.2.2.2
  have h₁ : μ.push (fun t => (t.1,t.2.1)) = X.pair Y := by
    apply ext_E
    intro f
    simp only [μ,E_push,E_pair,E_const]
  have h₂ : μ.push (fun t => (t.1,t.2.2)) = X.pair Y := by
    apply ext_E
    intro f
    simp only [μ,E_push,E_pair,E_const]
  have hA : ν.push A = X := (copies_fst μ observation Prod.fst).trans (pair_fst _ _)
  have hB : ν.push B = X := (copies_snd μ observation Prod.fst).trans (pair_fst _ _)
  have hC : ν.push C = Y := by
    refine (copies_snd μ observation (fun t => t.2.1)).trans ?_
    exact (push_snd X (Y.pair Y) Prod.fst).trans (pair_fst _ _)
  have hD : ν.push D = Y := by
    refine (copies_snd μ observation (fun t => t.2.2)).trans ?_
    exact (push_snd X (Y.pair Y) Prod.snd).trans (pair_snd _ _)
  have hBC : ν.push (fun t => (B t,C t)) = (ν.push B).pair (ν.push C) := by
    rw [hB,hC]
    exact (copies_snd μ observation (fun t => (t.1,t.2.1))).trans h₁
  have hBD : ν.push (fun t => (B t,D t)) = (ν.push B).pair (ν.push D) := by
    rw [hB,hD]
    exact (copies_snd μ observation (fun t => (t.1,t.2.2))).trans h₂
  have hBCD : ν.push (fun t => (B t,C t,D t)) =
      (ν.push B).pair ((ν.push C).pair (ν.push D)) := by
    rw [hB,hC,hD]
    refine (copies_snd μ observation id).trans ?_
    apply ext_E
    intro f
    exact μ.E_push id f
  have h₃ : loss X Y ≤ condH ν B A := copies_lower μ observation Prod.fst
  have h₄ := paired ν A B C D X Y W hA hB hBC hBD hBCD
    (shared μ observation Prod.fst (fun t => t.2.1) (fun _ _ he => (Prod.mk.inj he).1) X Y h₁)
    (shared μ observation Prod.fst (fun t => t.2.2) (fun _ _ he => (Prod.mk.inj he).2) X Y h₂) h
  have h₅ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hθ)
  linarith only [h₄,h₅]

end LogRank.Park.Two
