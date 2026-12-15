module
public import LogRank.CubePower.Barrier

/-! Extracting simultaneous high response and low program cost. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}


lemma event_large {u t : X → ℝ} {τ r : ℝ} (ht : 0 ≤ τ) (hr : 0 < r)
    (hu : ∀ x, 0 < μ x → u x ≤ 1)
    (hv : ∀ x, 0 < μ x → 0 ≤ t x)
    (he : 3 * τ ≤ μ.E u) (ha : μ.E t ≤ τ * r) :
    τ ≤ μ.prob (fun x => τ ≤ u x ∧ t x ≤ r) := by
  let A := fun x => τ ≤ u x ∧ t x ≤ r
  have hh : (μ.E u) * r ≤ τ*r + μ.prob A * r + μ.E t := by
    rw [Law.prob_E,← μ.E_const (τ*r),← Law.E_mul_right,← Law.E_mul_right,
      ← Law.E_add,← Law.E_add]
    refine μ.E_mono ?_
    intro x hx
    split
    next =>
      rw [one_mul]
      linarith [mul_nonneg ht hr.le,mul_le_of_le_one_left hr.le (hu x hx),hv x hx]
    next h =>
      rw [zero_mul,add_zero]
      by_cases hτ : τ ≤ u x
      · have h' : r < t x := lt_of_not_ge fun h' => h ⟨hτ,h'⟩
        linarith [mul_nonneg ht hr.le,mul_le_of_le_one_left hr.le (hu x hx)]
      linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hτ) hr.le,hv x hx]
  change τ ≤ μ.prob A
  apply le_of_mul_le_mul_right _ hr
  linarith [mul_le_mul_of_nonneg_right he hr.le]

lemma success_event {Q : Mat (ι × κ)} (hq : Contractive Q)
    (f : X → ι → ℝ) (v : X → κ → ℝ) {τ r : ℝ}
    (ht : 0 < τ) (hr : 0 < r)
    (hf : ∀ x, 0 < μ x → f x ⬝ᵥ f x ≤ 1)
    (hv : ∀ x, 0 < μ x → v x ⬝ᵥ v x ≤ 1)
    (he : 3 * τ ≤ μ.E (fun x => quad Q (pairVec (f x) (v x))))
    (ha : μ.E (fun x => (fixRight Q (v x)).trace) ≤ τ*r) :
    ∃ S : X → Prop, τ ≤ μ.prob S ∧ ∀ x, 0 < μ x → S x →
      direction (v x) ⬝ᵥ direction (v x) = 1 ∧
      τ ≤ quad Q (pairVec (f x) (direction (v x))) ∧
      (fixRight Q (direction (v x))).trace ≤ r/τ := by
  have hu (x) (hx : 0 < μ x) : quad Q (pairVec (f x) (v x)) ≤ v x ⬝ᵥ v x := by
    refine (hq.le _).trans ?_
    rw [pair_dot]
    exact mul_le_of_le_one_left (dot_nn _) (hf x hx)
  refine ⟨_,event_large ht.le hr (fun x hx => (hu x hx).trans (hv x hx))
    (fun x hx => (fixRight_effect hq (hv x hx)).1.trace_nonneg) he ha,?_⟩
  rintro x hx ⟨h₁,h₂⟩
  have hvo := h₁.trans (hu x hx)
  have hp := ht.trans_le hvo
  refine ⟨direction_unit hp,h₁.trans (direction_raises hq hp (hv x hx)),?_⟩
  rw [le_div_iff₀ ht,mul_comm]
  exact (mul_le_mul_of_nonneg_right hvo (hq.fixRight (direction_unit hp)).1.trace_nonneg).trans
    ((direction_trace hp Q).le.trans h₂)

def Posterior (μ : Law X) (f : X → ι → ℝ) (p C η : ℝ) : Prop :=
  ∀ ρ : Law X, ρ.AC μ → ∀ H : Mat ι, Contractive H →
    ρ.E (fun x => quad H (f x)) ≤ C * H.trace / p + η * (1 + ρ.KL μ)

lemma posterior_selected {p C η D K τ : ℝ} {f : X → ι → ℝ}
    (h : Posterior μ f p C η) (hc : 0 ≤ C) (he : 0 ≤ η)
    (hd : 0 < D) (ht : 0 < τ) {S B : X → Prop} (hs : τ ≤ μ.prob S)
    (hb : 0 < (μ.condition S).prob B) (hk : -log ((μ.condition S).prob B) ≤
      K * log (Fintype.card ι:ℝ))
    (hr : C / D + η * (1 + (-log τ + K * log (Fintype.card ι:ℝ))) ≤ τ^2/8)
    (W : Mat ι) (hw : Contractive W) (hm : D/p * W.trace ≤ 1) :
    ((μ.condition S).condition B).E (fun x => quad W (f x)) ≤ τ^2/8 := by
  have hs' := ht.trans_le hs
  rw [event_condition μ S B hs' hb]
  have ha := mul_pos hs' hb
  rw [event_prob] at ha
  refine (h _ (event_ac _ _) W hw).trans (le_trans ?_ hr)
  apply add_le_add
  · have h' : W.trace / p ≤ 1/D := by
      rw [le_div_iff₀ hd]
      convert hm using 1
      ring
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left h' hc
  rw [event_kl μ _ ha,← event_prob,log_mul hs'.ne' hb.ne']
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) he
  linarith [log_le_log ht hs]

end LogRank.CubePower
