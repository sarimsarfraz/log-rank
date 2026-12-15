module
public import LogRank.PPTWeighted.Action
public import LogRank.PPTWeighted.Barrier

/-!
# Directional reflection with moment bounds on both edges
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open PPTStrip Complex LogRank.PPT.Dual Reflection

theorem strip {F g : ℂ → ℂ} {d a : ℂ} {s C U : ℝ} {h : ℂ → ℝ}
    (hs : 0 < s) (hc : 0 < C) (hu : 0 ≤ U) (hf : Jet F d) (hg : Jet g a) (h0 : F 0 = 1)
    (hl : ∀ z : ℂ, z.re = 0 →
      ∃ b : ℝ, ‖g z - b‖^2 ≤ (C + U*‖z‖^2) * (2*(1-(F z).re)))
    (hr : ∀ z : ℂ, z.re = 1/2 →
      ‖g z - h z‖^2 ≤ (C + U*‖z‖^2) * (2*(1-(F z).re))) :
    Certificate (fun z => (g 0).re - (h z + h (conj z))/2) (d.re/s-s/2*(C+U)) := by
  let B := (g 0).re
  have hp : Differentiable ℂ (Q F g s B C U) := by
    have hf' := hf.entire
    have hg' := hg.entire
    unfold Q r
    fun_prop
  have hcert : Certificate (fun z => s * (B - (h z + h (conj z))/2))
      (d.re-s^2/2*(C+U)) := by
    refine ⟨Q F g s B C U,_,hp,Q_bounded hs hc hu hf.bounded hg.bounded,
      by simp [Q,r,h0],Q_derive hg.entire hf.deriv,?_,?_,?_⟩
    · rw [sub_re,add_re,re_ofReal_mul,sub_re,ofReal_re,re_ofReal_mul,add_re,ofReal_re,ofReal_re]
      unfold B
      linarith
    · intro z hz
      obtain ⟨b,hb⟩ := hl z hz
      have hm := Q_error (B := B) (by unfold InStrip; rw [hz]; norm_num) hs hc hu hb
      simpa [hz] using hm
    intro z hz
    have hz' : InStrip z := by unfold InStrip; rw [hz]; norm_num
    have h₁ := Q_error (B := B) hz' hs hc hu (hr z hz)
    have h₂ := Q_error (B := B) (z := conj z) hz' hs hc hu (hr _ hz)
    rw [conj_re] at h₂
    rw [hz] at h₁ h₂
    linarith only [h₁,h₂]
  apply (hcert.scale (inv_pos.mpr hs).le).mono
  · intro z _
    rw [inv_mul_cancel_left₀ hs.ne']
  · exact le_of_eq (by field_simp)

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype M] [Fintype N] [DecidableEq K] [DecidableEq L] [DecidableEq M] [DecidableEq N]

variable {G : State K} {W : State L} {V : State M} {R : State N}
    {D : I → Matrix L K ℂ} {E : I → Matrix N M ℂ}
    {Z : J → Matrix M K ℂ} {Y : J → Matrix N L ℂ}
    {T : Mat (I × J)} {s C U : ℝ}

theorem certificate (q : Data G W V R D E Z Y) (ht : T.IsHermitian)
    (hs : 0 < s) (hc : 0 < C) (hu : 0 ≤ U)
    (hl : ∀ z : ℂ, z.re = 0 → action T (leftA G V R E Z z) ≤ C + U*‖z‖^2)
    (hr : ∀ z : ℂ, z.re = 1/2 → action (pt T)ᵀ (rightA G D Z z) ≤ C + U*‖z‖^2) :
    Certificate (deviation G W V R D E Z Y T) (-gap G W V R / s - s/2*(C+U)) := by
  obtain ⟨d,hf,hd⟩ := q.derivative
  obtain ⟨a,hg⟩ := eval_jet G W V R D E Z Y T
  rw [← hd]
  refine strip (h := reference G D Z T) hs hc hu hf hg q.zero ?_ ?_
  · intro z hz
    have he := deficit ht (hl z hz) (q.leftA_mass hz) (q.leftB_mass hz)
    simp only [eval,q.left_eq hz,q.left_energy hz]
    exact ⟨_,he⟩
  intro z hz
  have he := deficit (herm_pt ht).transpose (hr z hz) (q.rightA_mass hz) (q.rightB_mass hz)
  have heq : eval G W V R D E Z Y T z =
      pairing (pt T)ᵀ (rightA G D Z z) (rightB W V R E Y z) := by
    rw [eval,reorder]
    simp only [q.right_eq hz,pairing,transpose_apply,pt,of_apply]
  rw [heq,q.right_energy hz]
  exact he

end LogRank.PPT.Weighted
