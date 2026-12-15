module
public import LogRank.PPTCubic.Frame

/-!
# A purely real variance criterion and exact bit accounting
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X Y : Type} [Fintype I] [Fintype Y]
  {u : X → I → ℝ} {v : Y → I → ℝ} {μ : Law Y} {f : X → Y → Bool} {κ : ℝ}

def centeredQuad (v : Y → I → ℝ) (a : I × I → ℝ) (y : Y) :=
  ∑ p, (v y p.1 * v y p.2 - delta p) * a p

/-- A purely real upper bound on the variance of every quadratic form,
normalized by the squared Frobenius norm of its coefficients. -/
def VarianceBound (μ : Law Y) (v : Y → I → ℝ) (κ : ℝ) :=
  ∀ a : I × I → ℝ, μ.E (fun y => centeredQuad v a y ^ 2) ≤ κ * ∑ p, a p^2

lemma centered_mean (hi : Isotropic μ v) (a : I × I → ℝ) :
    μ.E (centeredQuad v a) = 0 := by
  unfold Law.E centeredQuad
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun p _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul,mul_sub,sum_sub_distrib,μ.total,one_mul]
  simp only [mul_assoc]
  rw [show ∑ y, μ y * (v y p.1 * v y p.2) = delta p from hi p.1 p.2,
    sub_self,zero_mul]

lemma norm_sq (a : ℂ) : ‖a‖^2 = a.re^2 + a.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

lemma feature_value (μ : Law Y) (v : Y → I → ℝ) (a : I × I → ℂ) (y : Y) :
    ‖(feature μ v *ᵥ a) y‖^2 =
      μ y * (centeredQuad v (fun p => (a p).re) y)^2 +
      μ y * (centeredQuad v (fun p => (a p).im) y)^2 := by
  rw [norm_sq]
  simp only [Matrix.mulVec,dotProduct,feature,Matrix.of_apply,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,mul_assoc,← Finset.mul_sum,mul_pow,
    sq_sqrt (μ.nn y),centeredQuad]

lemma VarianceBound.operator (h : VarianceBound μ v κ) (hi : Isotropic μ v)
    (hk : 0 ≤ κ) : Op (centered (fourth μ v)) κ := by
  have he : Bounded (feature μ v) (√κ) := by
    intro a
    simp only [feature_value,sum_add_distrib,sq_sqrt hk]
    simp only [norm_sq,sum_add_distrib,mul_add]
    exact add_le_add (h _) (h _)
  have hh := he.adjoint.comp he
  rw [feature_gram hi,mul_self_sqrt hk] at hh
  exact hh

def depth (r : ℕ) (κ : ℝ) :=
  1 + 2^35 * κ * log ((r:ℝ)+1)^2 / log 2

lemma depth_eq (r : ℕ) (κ : ℝ) : rowCost r κ / log 2 = depth r κ := by
  rw [rowCost,add_div,div_self (log_pos (show (1:ℝ) < 2 by norm_num)).ne']
  rfl

variable [Fintype X]

lemma from_rows {r : ℕ} (hk : 1 ≤ κ)
    (h : log (univ.image f).card ≤ rowCost r κ) :
    (∃ k : ℕ, Sim.Sends f k ∧ Protocol f (k+1) ∧ ((k+1:ℕ):ℝ) ≤ 1 + 2*depth r κ) ∧
      JointRectangle f (1 + 2*depth r κ) := by
  have hs := Sim.sends_of_log f h
  have hp := common_output hs
  have h' : ((Sim.binaryLength (rowCost r κ)+1:ℕ):ℝ) ≤ 1 + 2*depth r κ := by
    rw [Nat.cast_add,Nat.cast_one,add_comm,← depth_eq,← mul_div_assoc]
    exact add_le_add_right (Sim.binaryLength_le (rowCost_nn _ hk)) _
  exact ⟨⟨_,hs,hp,h'⟩,hp.joint h'⟩

/-- A deterministic protocol and a joint-law rectangle from a variance bound.
No hypothesis on the smallest nonzero probability is necessary. -/
theorem communication (hf : Represents f u v) (hi : Isotropic μ v) (hk : 1 ≤ κ)
    (hb : VarianceBound μ v κ) :
    let B := depth (Fintype.card I) κ
    (∃ k : ℕ, Sim.Sends f k ∧ Protocol f (k+1) ∧ ((k+1:ℕ):ℝ) ≤ 1 + 2*B) ∧
      JointRectangle f (1 + 2*B) :=
  from_rows hk (frame_rows hf hi hk (hb.operator hi (zero_le_one.trans hk)))

end LogRank.PPT.Cubic
