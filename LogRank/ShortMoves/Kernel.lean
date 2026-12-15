module
public import LogRank.ShortMoves.Moments

/-! Capping each local product retains a constant fraction of every entry. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Entropy Real

namespace Factors

lemma clip {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < L) :
    a*b ≤ min a L * min b L + (a^2*b + b^2*a)*L⁻¹ := by
  have hx : 0 ≤ min a L * min b L := mul_nonneg (le_min ha hl.le) (le_min hb hl.le)
  by_cases h₁ : a ≤ L
  · by_cases h₂ : b ≤ L
    · rw [min_eq_left h₁,min_eq_left h₂]
      exact le_add_of_nonneg_right (by positivity)
    refine le_add_of_nonneg_of_le hx ?_
    rw [← div_eq_mul_inv,le_div_iff₀ hl]
    calc
      _ ≤ a*b*b := mul_le_mul_of_nonneg_left (le_of_not_ge h₂) (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ a^2*b by positivity]
  refine le_add_of_nonneg_of_le hx ?_
  rw [← div_eq_mul_inv,le_div_iff₀ hl]
  calc
    _ ≤ a*b*a := mul_le_mul_of_nonneg_left (le_of_not_ge h₁) (by positivity)
    _ ≤ _ := by nlinarith [show 0 ≤ b^2*a by positivity]

lemma twice_exp {x y : ℝ} (h : x+1 ≤ y) : 2*exp x ≤ exp y := by
  refine le_trans ?_ (exp_le_exp.mpr h)
  rw [exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

def limit (t G : ℝ) := exp (4*t*G+4)

lemma clip_error {t G q : ℝ} (h : -(t*G) ≤ q) :
    (exp (3*t*G) + exp (3*t*G))*(limit t G)⁻¹ ≤ exp (q-2) := by
  rw [← two_mul,mul_assoc,← div_eq_mul_inv,limit,← exp_sub]
  exact twice_exp (by linarith)

variable {ι : Type} [Fintype ι] {G t : ℝ}

def pad (x : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some i => x i

lemma pad_dot (x y : ι → ℝ) : pad x ⬝ᵥ pad y = x ⬝ᵥ y := by
  simp [dotProduct,Fintype.sum_option,pad]

theorem kernel (ht : 0 ≤ t) (hg : 0 ≤ G) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (W : (ι → ℝ) → Ω → ℝ),
      (∀ x, x ⬝ᵥ x ≤ G → ∀ z, 0 ≤ W x z ∧ W x z ≤ limit t G) ∧
      ∀ x y, x ⬝ᵥ x ≤ G → y ⬝ᵥ y ≤ G →
        (exp (t*(x ⬝ᵥ y)-2) ≤ μ.E (fun z => W x z * W y z)) ∧
        (μ.E (fun z => W x z * W y z) ≤ exp (t*(x ⬝ᵥ y))) := by
  obtain ⟨Ω,_,μ,W,hn,hw⟩ := moments (ι := Option ι) ht hg
  let L := limit t G
  have hL : 0 < L := exp_pos _
  let U (x : ι → ℝ) := W (pad x)
  have hp (x : ι → ℝ) (hx : x ⬝ᵥ x ≤ G) : pad x ⬝ᵥ pad x ≤ G := by rwa [pad_dot]
  have hu x hx := hn (pad x) (hp x hx)
  have hc (x : ι → ℝ) (hx : x ⬝ᵥ x ≤ G) (z : Ω) : 0 ≤ min (U x z) L :=
    le_min (hu x hx z) hL.le
  refine ⟨Ω,inferInstance,μ,fun x z => min (U x z) L,fun x hx z =>
    ⟨hc x hx z,min_le_right _ _⟩,?_⟩
  intro x y hx hy
  obtain ⟨h₁,h₂,h₃⟩ := hw _ _ (hp x hx) (hp y hy)
  have h₄ := (hw _ _ (hp y hy) (hp x hx)).2.2
  rw [pad_dot] at h₁ h₂
  refine ⟨?_,le_trans (μ.E_mono fun z _ => mul_le_mul (min_le_left _ _)
    (min_le_left _ _) (hc y hy z) (hu x hx z)) h₂⟩
  have he := μ.E_mono fun z (_ : 0 < μ z) => clip (hu x hx z) (hu y hy z) hL
  rw [Law.E_add,Law.E_mul_right,Law.E_add] at he
  have hlo : -(t*G) ≤ t*(x ⬝ᵥ y) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (dot_bound hg hx hy)).1 ht
  have hd := (mul_le_mul_of_nonneg_right (add_le_add h₃ h₄)
    (inv_nonneg.mpr hL.le)).trans (clip_error hlo)
  have hh := twice_exp (show t*(x ⬝ᵥ y)-2+1 ≤ t*(x ⬝ᵥ y)-1 by linarith)
  unfold U
  linarith only [hh,h₁,he,hd]

end Factors
end LogRank.ShortMoves
