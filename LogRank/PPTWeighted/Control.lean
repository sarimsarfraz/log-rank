module
public import LogRank.PPTWeighted.Left
public import LogRank.PPTWeighted.Right
public import LogRank.PPTWeighted.Certificate

/-!
# A moment bound along all prefixes of the message sequence
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Reflection Table LogRank.PPT.Dual

variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}
    {ρ : X → State I} {σ : X → State J} {T : Mat (I × J)} {B C U : ℝ}

def Edges (ρ : X → State I) (σ : X → State J) (T : Mat (I × J)) (C U : ℝ)
    (G : State (X × K)) : Prop :=
  (∀ z : ℂ, z.re = 0 → action T (front G ρ σ z) ≤ C + U*‖z‖^2) ∧
  (∀ z : ℂ, z.re = 1/2 →
    action (pt T)ᵀ (rightA G (slot ρ K) (slot σ K) z) ≤ C + U*‖z‖^2)

/-- Only the finitely many states in the actual iteration are tested. -/
def Safe (ρ : X → State I) (σ : X → State J) (T : Mat (I × J)) (C U : ℝ) :
    ∀ (_ : ℕ) {K : Type} [Fintype K] [DecidableEq K], State (X × K) → Prop
  | 0, _, _, _, _ => True
  | n+1, _, _, _, G => Edges ρ σ T C U G ∧ Safe ρ σ T C U n (extend G ρ)

lemma Edges.neg (h : Edges ρ σ T C U G) : Edges ρ σ (-T) C U G := by
  have he : pt (-T) = -(pt T) := rfl
  simpa only [Edges,he,transpose_neg,action_neg] using h

lemma Safe.neg {n : ℕ} (h : Safe ρ σ T C U n G) : Safe ρ σ (-T) C U n G := by
  induction n generalizing K with
  | zero => trivial
  | succ n ih =>
    rw [Safe] at h ⊢
    exact ⟨h.1.neg,ih h.2⟩

lemma safe_of_directional (h : Good μ p G)
    (hρ : ∀ x, (ρ x).A.PosDef) (hσ : ∀ x, (σ x).A.PosDef)
    (ht : Directional μ ρ σ T B) (hc : B^2 ≤ C) (hu : 0 ≤ U) (n : ℕ) :
    Safe ρ σ T C U n G := by
  induction n generalizing K with
  | zero => trivial
  | succ n ih =>
    rw [Safe]
    exact ⟨⟨fun z hz => (left_bound h hσ ht.2.2.1 hz).trans
        (le_add_of_le_of_nonneg hc (by positivity)),
      fun z hz => (right_bound h ht.2.2.2 hz).trans
        (le_add_of_le_of_nonneg hc (by positivity))⟩,ih (h.extend hρ)⟩

lemma append (h : Good μ p G)
    (hρ : ∀ x, (ρ x).A.PosDef) (hσ : ∀ x, (σ x).A.PosDef)
    (ht : T.IsHermitian) (hc : 0 < C) (hu : 0 ≤ U)
    (he : Edges ρ σ T C U G) {s : ℝ} (hs : 0 < s) :
    Certificate (fun z => loss μ (fun x y => score T (ρ x) (σ y)) (paired G z))
      ((potential μ (extend G ρ) σ - potential μ G σ)/s - s/2*(C+U)) := by
  have hcert := certificate (message_square h.pd hρ hσ) ht hs hc hu he.1 he.2
  have he : deviation G (extend G ρ) (extend G σ) (extend (extend G ρ) σ)
      (slot ρ K) (past ρ J K) (slot σ K) (slot σ (I × K)) T =
      fun z => loss μ (fun x y => score T (ρ x) (σ y)) (paired G z) := by
    funext z
    rw [deviation,h.eval_initial hρ hσ,reference_score,reference_score,Good.loss_paired]
  have hd : -gap G (extend G ρ) (extend G σ) (extend (extend G ρ) σ) =
      potential μ (extend G ρ) σ - potential μ G σ := by
    unfold gap potential
    ring
  rwa [he,hd] at hcert

end LogRank.PPT.Weighted
