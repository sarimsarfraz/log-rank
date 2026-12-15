module
public import LogRank.PPTAppend.Main

/-!
# Conditional states of the rotated channel
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Reflection Block

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def localGram (G : State K) (F : J → Matrix (X × L) K ℂ) (x : X) : Mat J :=
  of fun i j => ∑ l, (F i * G.A * (F j)ᴴ) (x,l) (x,l)

omit [Fintype X] [Fintype J] in
lemma local_psd (G : State K) (F : J → Matrix (X × L) K ℂ) (x : X) :
    (localGram G F x).PosSemidef := by
  let A : L → Matrix J K ℂ := fun l => of fun j k => F j (x,l) k
  have he : localGram G F x = ∑ l, A l * G.A * (A l)ᴴ := by
    ext i j : 1
    simp only [localGram, A, of_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [he]
  exact posSemidef_sum _ fun _ _ => G.psd.mul_mul_conjTranspose_same _

omit [Fintype J] in
lemma local_sum (G : State K) (F : J → Matrix (X × L) K ℂ) (i j : J) :
    ∑ x, localGram G F x i j = (F i * G.A * (F j)ᴴ).trace := by
  rw [trace,Fintype.sum_prod_type]
  rfl

variable [DecidableEq X] [DecidableEq J] [DecidableEq K]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}
    {σ : X → State J} {z : ℂ}

def moved (G : State (X × K)) (σ : X → State J) (z : ℂ) (i : J) :=
  (extend G σ).cp (-z) * slot σ K i

lemma moved_product (G : State (X × K)) (σ : X → State J) (hz : z.re = 0) (i j : J) :
    moved G σ z i * G.A * (moved G σ z j)ᴴ =
      (extend G σ).cp (-z) * (slot σ K i * G.A * (slot σ K j)ᴴ) * (extend G σ).cp z := by
  simp only [moved,conjTranspose_mul,State.cp_adj,map_neg,Square.reverse hz,
    neg_neg,Matrix.mul_assoc]

lemma moved_mean (h : Good μ p G) (σ : X → State J) (hz : z.re = 0) :
    ∑ x, localGram G (moved G σ z) x = (mean μ σ).A := by
  ext i j : 1
  rw [Matrix.sum_apply,local_sum,moved_product G σ hz,trace_mul_cycle]
  rw [← Matrix.mul_assoc,State.cp_neg',Matrix.one_mul,h.outcome]

lemma moved_trace (h : Good μ p G) (hσ : ∀ x, (σ x).A.PosDef)
    (hz : z.re = 0) (x : X) :
    (localGram G (moved G σ z) x).trace = (μ x:ℂ) := by
  have he : ∑ i, moved G σ z i * G.A * (moved G σ z i)ᴴ = (extend G σ).A := by
    simp_rw [moved_product G σ hz,← Matrix.sum_mul,← Matrix.mul_sum,
      (extend_channel h.pd hσ).push]
    rw [State.cp_comm,Matrix.mul_assoc,State.cp_neg,Matrix.mul_one]
  rw [trace]
  simp only [diag_apply,localGram,of_apply]
  rw [sum_comm]
  simp only [← Matrix.sum_apply, he, (h.extend hσ).block, ↓reduceIte, Complex.ofReal_mul,
    ← Finset.mul_sum,← Complex.ofReal_sum,Law.total,Complex.ofReal_one,mul_one]

def moved_state (h : Good μ p G) (hσ : ∀ x, (σ x).A.PosDef)
    (hz : z.re = 0) (x : X) : State J where
  A := (μ x)⁻¹ • localGram G (moved G σ z) x
  psd := (local_psd _ _ _).smul (inv_nonneg.mpr (μ.nn x))
  tr := by
    rw [trace_smul,moved_trace h hσ hz,Complex.real_smul,Complex.ofReal_inv,
      inv_mul_cancel₀ (by exact_mod_cast (h.full x).ne')]

lemma moved_state_weight (h : Good μ p G) (hσ : ∀ x, (σ x).A.PosDef)
    (hz : z.re = 0) (x : X) :
    μ x • (moved_state h hσ hz x).A = localGram G (moved G σ z) x := by
  rw [moved_state,smul_smul,mul_inv_cancel₀ (h.full x).ne',one_smul]

lemma moved_state_mean (h : Good μ p G) (hσ : ∀ x, (σ x).A.PosDef) (hz : z.re = 0) :
    (mean μ (moved_state h hσ hz)).A = (mean μ σ).A := by
  simp only [mean,moved_state_weight]
  exact moved_mean h σ hz

end LogRank.PPT.Weighted
