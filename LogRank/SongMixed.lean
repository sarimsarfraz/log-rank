module
public import LogRank.SongMixed.Pointwise

/-!
# Simultaneous list estimates in the Song–Zhang argument

If both sides failed, their two average traces would have product at least
81/1600. The mixed identity and the direction, variance and dual bounds
put that product below 1/125 + 2/50, a contradiction.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

namespace Mix.Test
variable {Ω Ψ ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype Ψ]
  {D : Test Ω ι} {E : Test Ψ ι} {V : ℝ} {σ : ι → ℝ}

private lemma E_div (p : Law Ω) (f : Ω → ℝ) (r : ℝ) :
    p.E (fun w => f w / r) = p.E f / r := by
  simp only [div_eq_mul_inv,Law.E_mul_right]

private lemma conditional (gD : D.Good σ V) (gE : E.Good σ V) (hV : 0 < V) (w : Ω) :
    E.p.E (fun r => D.localCost σ V w (E.vec r)) ≤ 253/10^5 + 2 * total (D.N w) := by
  have ha := (gE.variance (D.B w)).trans (gD.bounds w).size
  have hb := (gD.bounds w).weight
  have hc := (gD.bounds w).size
  have hd : E.p.E (fun r => defect (D.N w) (E.vec r)) / V ≤ total (D.N w) := by
    rw [div_le_iff₀ hV,mul_comm]
    exact defect_bound gE.variance _
  simp only [localCost,Law.E_add,Law.E_mul_left,E_div,hs_weight gE.white,hs_blend gE.white,
    hs_lin gE.white]
  linarith only [ha,hb,hc,hd]

lemma expense_le (gD : D.Good σ V) (gE : E.Good σ V) (hd : 0 < Fintype.card ι) (hV : 0 < V) :
    D.p.E (fun w => E.p.E (fun r => D.expense E σ V w r)) ≤ 1/50 := by
  have hl := D.p.E_mono (fun w _ => conditional gD gE hV w)
  rw [Law.E_add,Law.E_const,Law.E_mul_left] at hl
  have ht := total_bound gD hd
  have hu := E.p.E_le_of_forall_le (fun r _ => dual_bound gD (gE.bounds r))
  rw [Law.E_comm] at hu
  simp only [expense,Law.E_add]
  linarith only [hl,ht,hu]

theorem incompatible {X Y : Type} [Fintype X] [Fintype Y]
    {u : X → ι → ℝ} {v : Y → ι → ℝ}
    (hD : D.Tied u σ) (hE : E.Tied v σ) (gD : D.Good σ V) (gE : E.Good σ V)
    (hd : 0 < Fintype.card ι) (hV : 0 < V) (hσ : ∀ i, 0 < σ i)
    (hs : ∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1) : False := by
  have hb := D.p.E_mono fun w _ => E.p.E_mono fun r _ =>
    pointwise hD hE gD gE hV hσ hs w r
  simp only [Law.E_mul_left,Law.E_mul_right,Law.E_add,Law.E_const] at hb
  have hl := expense_le gD gE hd hV
  have hr := expense_le gE gD hd hV
  rw [Law.E_comm] at hr
  have ht := mul_le_mul gD.signal gE.signal (by norm_num) ((by norm_num : (0:ℝ) ≤ 9/40).trans gD.signal)
  linarith only [hb,hl,hr,ht]

end Mix.Test

/-- The mixed estimate with the dual trace test in `Bad`. -/
theorem mixed : Mixed := by
  intro X Y ι _ _ _ _ μ ν u v σ V hd hV hσ _ hw₁ hw₂ hv₁ hv₂ hs
  by_contra! hf
  obtain ⟨Ω,_,D,hD,gD⟩ := Mix.exists_test μ u σ hd hw₁ hv₁ hf.1
  obtain ⟨Ψ,_,E,hE,gE⟩ := Mix.exists_test ν v σ hd hw₂ hv₂ hf.2
  exact Mix.Test.incompatible hD hE gD gE hd (by linarith) hσ hs

end LogRank.SongZhang
