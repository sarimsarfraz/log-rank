module
public import LogRank.PPTDual.Sharp
public import LogRank.PPTPower.Flow

/-! A reflection estimate suitable for arbitrary convex combinations. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Dual
open Finset
open scoped Classical ComplexConjugate
open PPTStrip

open Complex

theorem certificate {F g : ℂ → ℂ} {d a : ℂ} {s : ℝ} {h : ℂ → ℝ}
    (hs : 0 < s) (hf : Jet F d) (hg : Jet g a) (h0 : F 0 = 1)
    (hl : ∀ z : ℂ, z.re = 0 → ∃ b : ℝ, ‖g z - b‖^2 ≤ 2*(1-(F z).re))
    (hr : ∀ z : ℂ, z.re = 1/2 → ‖g z - h z‖^2 ≤ 2*(1-(F z).re)) :
    Certificate (fun z => (g 0).re - (h z + h (conj z))/2) (d.re/s-s/2) := by
  let B := (g 0).re
  have hp : Differentiable ℂ (P F g s B) := by
    have hf' := hf.entire
    have hg' := hg.entire
    unfold P barrier
    fun_prop
  have hc : Certificate (fun z => s * (B - (h z + h (conj z))/2)) (d.re-s^2/2) := by
    refine ⟨P F g s B,_,hp,P_bounded hs hf.bounded hg.bounded,
      by simp [P,barrier,h0],P_derive hg.entire hf.deriv,?_,?_,?_⟩
    · rw [add_re,re_ofReal_mul,sub_re,add_re,re_ofReal_mul,sub_re,ofReal_re,
        ← ofReal_pow,ofReal_re]
      unfold B
      linarith
    · intro z hz
      obtain ⟨b,hb⟩ := hl z hz
      have hm := P_error (B := B) (by unfold InStrip; rw [hz]; norm_num) hs hb
      simpa [hz] using hm
    intro z hz
    have hz' : InStrip z := by unfold InStrip; rw [hz]; norm_num
    have h₁ := P_error (B := B) hz' hs (hr z hz)
    have h₂ := P_error (B := B) (z := conj z) hz' hs (hr _ hz)
    rw [conj_re] at h₂
    rw [hz] at h₁ h₂
    linarith only [h₁,h₂]
  apply (hc.scale (inv_pos.mpr hs).le).mono
  · intro z _
    rw [inv_mul_cancel_left₀ hs.ne']
  · exact le_of_eq (by field_simp)

end LogRank.PPT.Dual
