module
public import LogRank.SongZhang.Budget
public import LogRank.SongZhang.Observation

/-! Trading a multiplicative potential decrease for a mutual information charge. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X]

def price (h B F K : ℝ) : ℝ := 4*h*log (1+F) + B⁻¹*K

lemma price_nn {h B F K : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B) (hF : 0 ≤ F) (hK : 0 ≤ K) :
    0 ≤ price h B F K :=
  add_nonneg (mul_nonneg (by positivity) (log_nonneg (by linarith))) (by positivity)

lemma price_total {h B F K U : ℝ} (hh : 0 ≤ h) (hB : 0 < B) (hF : 0 ≤ F)
    (ht : price h B F K ≤ U) : K ≤ U*B := by
  have h₁ : 0 ≤ 4*h*log (1+F) :=
    mul_nonneg (by positivity) (log_nonneg (by linarith))
  rw [← div_le_iff₀ hB,div_eq_inv_mul]
  exact le_trans (le_add_of_nonneg_left h₁) ht

lemma price_add {h B F F' K K' u u' : ℝ} (hB : 0 < B) (hu : u' ≤ u + B)
    (hs : price h B F' K' ≤ price h B F K - 2) :
    price h B F' (K'+u') ≤ price h B F (K+u) - 1 := by
  have h₁ := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hB.le)
  rw [mul_add,inv_mul_cancel₀ hB.ne'] at h₁
  unfold price at *
  linarith

lemma log_drop {F h : ℝ} (hf : 0 ≤ F) (hh : 0 < h) (p : Law X) (f : X → ℝ)
    (hn : ∀ x, 0 ≤ f x) (he : p.E f ≤ F - (1+F)/h) :
    p.E (fun x => log (1 + f x)) ≤ log (1+F) - h⁻¹ := by
  have ha : 0 < 1+F := by linarith
  have t := p.E_mono (f := fun x => log (1+f x))
    (g := fun x => log (1+F) + ((1+F)⁻¹ * (1+f x) - 1)) (fun x _ => by
      have hb : 0 < 1+f x := by linarith [hn x]
      have z := log_le_sub_one_of_pos (div_pos hb ha)
      rw [log_div hb.ne' ha.ne',div_eq_inv_mul] at z
      linarith)
  refine t.trans ?_
  rw [Law.E_add,Law.E_const,Law.E_sub,Law.E_const,Law.E_mul_left,Law.E_add,Law.E_const]
  have g := mul_le_mul_of_nonneg_left (add_le_add_right he 1) (inv_nonneg.mpr ha.le)
  calc
    _ ≤ log (1+F) + ((1+F)⁻¹ * (1 + (F - (1+F)/h)) - 1) := by linarith
    _ = _ := by field_simp; ring

lemma choose_gain {p : Law X} (o : Obs p X) (ho : o.q = p) (μ : Law X)
    (f : X → ℝ) {F h B : ℝ} (hf : 0 ≤ F) (hh : 0 < h) (hB : 0 < B)
    (hn : ∀ x, 0 ≤ f x) (he : p.E f ≤ F - (1+F)/h) (hc : o.cost ≤ B) :
    ∃ x, 0 < p x ∧ price h B (f x) ((o.post x).KL μ) ≤ price h B F (p.KL μ) - 2 := by
  let S (x : X) := price h B (f x) ((o.post x).KL μ)
  have h₁ := mul_le_mul_of_nonneg_left (log_drop hf hh p f hn he)
    (show 0 ≤ 4*h by positivity)
  rw [mul_sub,mul_assoc 4 h h⁻¹,mul_inv_cancel₀ hh.ne',mul_one] at h₁
  have h₂ := o.avg_kl μ
  rw [ho] at h₂
  have h₃ := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hB.le)
  rw [inv_mul_cancel₀ hB.ne'] at h₃
  have h₄ : 0 < p.E (fun x => (price h B F (p.KL μ) - 2) - S x) := by
    rw [Law.E_sub,Law.E_const]
    unfold S price
    rw [Law.E_add,Law.E_mul_left,Law.E_mul_left,h₂]
    linarith
  obtain ⟨x,hx,ht⟩ := p.exists_of_E_pos h₄
  exact ⟨x,hx,(sub_pos.mp ht).le⟩

/-- A nonnegative score within one of its infimum cannot decrease by one. -/
lemma descend (P : ℝ → Prop) (h₀ : ∃ z, P z) (h₁ : ∀ z, P z → 0 ≤ z)
    {Q : Prop} (step : ∀ z, P z → Q ∨ ∃ y, P y ∧ y ≤ z-1) : Q := by
  let S := {z | P z}
  have hh : S.Nonempty := h₀
  have hb : BddBelow S := ⟨0,fun z hz => h₁ z hz⟩
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_csInf_lt hh (by linarith : sInf S < sInf S + 1)
  rcases step z hz with h | ⟨y,hy,hy'⟩
  · exact h
  exact False.elim (by linarith [csInf_le hb (show y ∈ S from hy)])

end LogRank.SongZhang.Gram
