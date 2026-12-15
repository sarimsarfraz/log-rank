module
public import LogRank.PPTEntropy.Joint
public import LogRank.PPTEntropy.Mixture
public import LogRank.PPTHilbert.Basic

/-! Entropy increase under a trace-preserving map. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

variable {G : State K} {W : State L} {D : I → Matrix L K ℂ}

omit [DecidableEq L] [Fintype L] in
lemma push_factor (G : State K) (D : Matrix L K ℂ) :
    (D * G.factor) * (D * G.factor)ᴴ = D * G.A * Dᴴ := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc D,G.factor_right]

omit [DecidableEq L] in
lemma push_weight (G : State K) (D : Matrix L K ℂ) :
    ∑ k, ∑ l, ‖(D * G.factor) l k‖^2 = (D * G.A * Dᴴ).trace.re := by
  rw [← mass_eq,mass,hs,trace_mul_comm,push_factor]

omit [DecidableEq I] [DecidableEq L] in
lemma iso_weight (G : State K) (h : ∑ i, (D i)ᴴ * D i = 1) (k : K) :
    ∑ i, ∑ l, ‖(D i * G.factor) l k‖^2 = G.eig k := by
  simp_rw [← gram_col]
  rw [← Complex.re_sum,← Matrix.sum_apply]
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc _ (D _) G.factor]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,h,Matrix.one_mul,G.factor_left,
    diagonal_apply_eq,Complex.ofReal_re]

omit [DecidableEq I] in
lemma entropy_push (h : ∑ i, (D i)ᴴ * D i = 1) (hp : ∑ i, D i * G.A * (D i)ᴴ = W.A)
    (p : Law I) (hw : ∀ i, (D i * G.A * (D i)ᴴ).trace.re = p i) :
    W.H ≤ G.H + p.H := by
  have he : ∑ i, (D i * G.factor) * (D i * G.factor)ᴴ = W.A := by
    simpa only [push_factor] using hp
  refine (entropy_join he).trans ?_
  rw [G.H_eq,add_comm]
  exact subadditive p G.spectrum (fun i k => ∑ l, ‖(D i * G.factor) l k‖^2)
    (fun _ _ => by positivity) (fun i => (push_weight G (D i)).trans (hw i)) (iso_weight G h)

omit [DecidableEq I] in
lemma entropy_push_dim (h : ∑ i, (D i)ᴴ * D i = 1)
    (hp : ∑ i, D i * G.A * (D i)ᴴ = W.A) :
    W.H ≤ G.H + log (Fintype.card I:ℝ) := by
  let p : Law I := {
    mass := fun i => (D i * G.A * (D i)ᴴ).trace.re
    nn := fun i => by rw [← push_weight]; positivity
    total := by rw [← Complex.re_sum,← trace_sum,hp,W.tr,Complex.one_re] }
  refine (entropy_push h hp p (fun _ => rfl)).trans (add_le_add le_rfl ?_)
  simpa only [card_univ] using p.H_le_log_card univ (by simp)

end LogRank.PPT
