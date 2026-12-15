module
public import LogRank.PPTWeighted.Action
public import LogRank.PPTWeighted.Local

/-!
# Rotation preserves the two prescribed means on the first edge
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Reflection Block
variable {X I J K L M : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype M] [DecidableEq K] [DecidableEq M] {z : ℂ}

lemma overlap (G : State K) (R : State M) (E D : Matrix M L ℂ) (F H : Matrix L K ℂ)
    (hG : G.A.PosDef) (hz : z.re = 0) :
    hs (R.cp z * E * F * G.cp (1/2)) (R.cp z * D * H * G.cp (1/2)) =
      (Eᴴ * D * (H * G.A * Fᴴ)).trace := by
  simp only [hs,conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R.cp z)ᴴ (R.cp z),R.cp_adj,Square.reverse hz,R.cp_neg,Matrix.one_mul,
    trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [G.cp_adj,G.cp_full hG _ _ (Square.halves (by norm_num)),trace_mul_comm]
  simp only [Matrix.mul_assoc]

variable [DecidableEq X] [DecidableEq J] [DecidableEq I]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}
    {ρ : X → State I} {σ : X → State J} {T : Mat (I × J)} {B : ℝ}

lemma past_gram (ρ : X → State I) (i j : I) :
    (past ρ J K i)ᴴ * past ρ J K j = label (J × K) (fun x => (ρ x).A j i) := by
  rw [← slot_gram]
  ext a b : 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Fintype.sum_equiv (swapSlots X I J K) _ _ fun _ => rfl

def front (G : State (X × K)) (ρ : X → State I) (σ : X → State J) (z : ℂ) :=
  leftA G (extend G σ) (extend (extend G ρ) σ) (past ρ J K) (slot σ K) z

lemma front_eq (G : State (X × K)) (ρ : X → State I) (σ : X → State J)
    (z : ℂ) (a : I × J) :
    front G ρ σ z a = (extend (extend G ρ) σ).cp z * past ρ J K a.1 *
      moved G σ z a.2 * G.cp (1/2) := by
  simp only [front,leftA,Square.step,moved,Matrix.mul_assoc]

lemma front_overlap (h : Good μ p G) (ρ : X → State I) (hσ : ∀ x, (σ x).A.PosDef)
    (hz : z.re = 0) (a b : I × J) :
    hs (front G ρ σ z a) (front G ρ σ z b) =
      ∑ x, (μ x:ℂ) * ((ρ x).A b.1 a.1 * (moved_state h hσ hz x).A b.2 a.2) := by
  rw [front_eq,front_eq,overlap _ _ _ _ _ _ h.pd hz,past_gram,trace,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have he := congrArg (fun A : Mat J => A b.2 a.2) (moved_state_weight h hσ hz x)
  simp only [Matrix.smul_apply,Complex.real_smul,localGram,of_apply] at he
  simp only [diag_apply,label,diagonal_mul,← Finset.mul_sum]
  rw [← he]
  ring

lemma left_action (h : Good μ p G) (ρ : X → State I) (hσ : ∀ x, (σ x).A.PosDef)
    (T : Mat (I × J)) (hz : z.re = 0) :
    action T (front G ρ σ z) =
      μ.E (fun x => score (T*T) (ρ x) (moved_state h hσ hz x)) := by
  simp only [action,pairing,front_overlap h ρ hσ hz]
  exact reduce_scores ρ (moved_state h hσ hz) μ (T*T)

lemma left_bound (h : Good μ p G) (hσ : ∀ x, (σ x).A.PosDef)
    (ht : Moment μ ρ (mean μ σ).A T B) (hz : z.re = 0) :
    action T (front G ρ σ z) ≤ B^2 := by
  rw [left_action h ρ hσ T hz]
  exact ht _ (moved_state_mean h hσ hz)

end LogRank.PPT.Weighted
