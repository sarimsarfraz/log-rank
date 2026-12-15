module

public import LogRank.ScaleAffine.Normalize

/-!
# Pointwise cost of the corrected Stein contraction
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

namespace Noise

variable {D V X : Type} [Fintype X] [Fintype V] {N : Noise X V} {E B ω : ℝ}
  {K R : (V → ℝ) → (V → ℝ) → ℝ}

lemma trace_delta (N : Noise X V) :
    ∑ v, vnorm (N.rootΔ.col v)^2 = N.Δ.trace := by
  simp only [vnorm_sq]
  have he := congrArg Matrix.trace N.delta_cross
  simpa only [cross,trace_sum,trace_vecMulVec] using he

lemma charge_bound (h : ∀ x y, |K x y| ≤ vnorm x * vnorm y * B)
    (hb : 0 ≤ B) (hΔ : N.Δ.trace ≤ 2*ω) (t : Role D V) :
    |N.charge t K| ≤ 2*ω*B := by
  have hh : |∑ v, K (N.rootΔ.col v) (N.rootΔ.col v)| ≤ 2*ω*B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ =>
      h (N.rootΔ.col v) _).trans ?_)
    simp only [← sq,← Finset.sum_mul,N.trace_delta]
    exact mul_le_mul_of_nonneg_right hΔ hb
  unfold charge
  split
  · exact hh
  rw [abs_zero]
  exact (abs_nonneg _).trans hh

lemma partner_bound (hr : Bdd N.μ N.r 1) (hw : Bdd N.μ N.w 2) (t : Role D V)
    {x : X} (hx : 0 < N.μ x) :
    vnorm (t.partner (N.r x) (N.w x)) ≤ 3 := by
  have ha : vnorm (N.r x + N.w x) ≤ 3 :=
    (vnorm_add _ _).trans ((add_le_add (hr x hx) (hw x hx)).trans (by norm_num))
  have hb : vnorm (N.w x) ≤ 3 := (hw x hx).trans (by norm_num)
  cases t <;> simp only [Role.partner] <;> assumption

lemma terms_bound (hr : Bdd N.μ N.r 1) (hw : Bdd N.μ N.w 2)
    (h : ∀ x y, |R x y - K x y| ≤ vnorm x * vnorm y * E)
    (he : 0 ≤ E) (t : Role D V) :
    |N.terms t R - N.terms t K| ≤ 3*E := by
  rw [terms,terms,← Law.E_sub]
  refine (N.μ.abs_E_le _).trans (N.μ.E_le_of_forall_le fun x hx => ?_)
  refine (h _ _).trans (mul_le_mul_of_nonneg_right ?_ he)
  exact (mul_le_of_le_one_left (vnorm_nn _) (hr x hx)).trans (partner_bound hr hw t hx)

lemma contraction_bound (hr : Bdd N.μ N.r 1) (hw : Bdd N.μ N.w 2)
    (hΔ : N.Δ.trace ≤ 2*ω) (hω : ω ≤ 1)
    (he : 0 ≤ E) (hb : 0 ≤ B) (hw' : ω*B ≤ E)
    (hk : Resolves K)
    (hs : ∀ (x y : V → ℝ) (s t : ℝ), R (s • x) (t • y) = (s*t)*R x y)
    (ha : ∀ x y, vnorm x ≤ 1 → vnorm y ≤ 1 → |R x y| ≤ B)
    (hd : ∀ x y, vnorm x ≤ 1 → vnorm y ≤ 1 → |R x y - K x y| ≤ E)
    (t : Role D V) :
    |N.terms t R - (N.terms t K + N.charge t K)| ≤ 7*E := by
  have hu (x y : V → ℝ) (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) :
      |K x y| ≤ B+E := by
    have h' := abs_sub_le (K x y) (R x y) 0
    rw [sub_zero,abs_sub_comm (K x y),sub_zero] at h'
    linarith only [h',ha x y hx hy,hd x y hx hy]
  have ht := terms_bound hr hw (scale_bound (K := fun x y => R x y - K x y)
    (fun x y s u => by rw [hs,hk.scale,mul_sub]) hd) he t
  have hc := charge_bound (scale_bound hk.scale hu) (add_nonneg hb he) hΔ t
  rw [← sub_sub]
  refine (abs_sub _ _).trans ?_
  linarith only [ht,hc,hw',mul_le_mul_of_nonneg_right hω he]

end Noise
end LogRank.ScaleAffine
