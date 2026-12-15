module

public import LogRank.TangentBudget.Restriction

/-!
# Regularization and variance at block start
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleTransfer ScaleModel
variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U]
  {μ ν : Law X} {f : X → V → ℝ} {y : X → U → ℝ}
  {p : Plan} {K C₀ C r : ℝ} {D L₀ L B U' J : ℕ}

lemma centered_formula (μ : Law X) (y : X → U → ℝ) (z : U → ℝ) :
    (μ.E fun x => vnorm (y x - z)^2) =
      (μ.E fun x => y x ⬝ᵥ y x) + z ⬝ᵥ z - 2*(μ.E fun x => y x ⬝ᵥ z) := by
  simp only [vnorm_sq,dot_sub_sq,Law.E_sub,Law.E_add,Law.E_mul_left,Law.E_const]

lemma centered_min (μ : Law X) (y : X → U → ℝ) (z : U → ℝ) :
    (μ.E fun x => vnorm (y x - mean μ y)^2) ≤ (μ.E fun x => vnorm (y x - z)^2) := by
  have h := dot_nn (mean μ y-z)
  rw [dot_sub_sq] at h
  rw [centered_formula,centered_formula,← mean_dot,← mean_dot]
  linarith only [h]

namespace Checks
variable (q : Checks p K C₀ C D L₀ L B U' J)
include q

/-- A single normalized coordinate field yields both scalar and linear tests. -/
theorem regular (hk : 2 ≤ K) (hreg : Regularization J) (hr : 0 < r)
    (hr' : r+p.σ ≤ 1) (hd : (Fintype.card V:ℝ) ≤ K^p.D₀) (hb : Bdd μ f 1) :
    ∃ ν, Change μ ν (K^(r+p.σ)) ∧ Scalar ν K r f ∧
      Mixed ν K r f (fun _ (_ : Unit) => 1) := by
  have hJ : (2 + log (2 + (Fintype.card Unit : ℝ)) + log (2*p.D₀) + 1/(r+p.σ-r))^J ≤
      log K := by
    simpa only [Fintype.card_unit,Nat.cast_one,add_sub_cancel_left] using q.regularize
  obtain ⟨ν,hν,hs,_,hl⟩ := hreg (V := fun _ : Unit => V) hk
    (by linarith [q.D₀_ge] : 1 ≤ p.D₀) hr (by linarith [q.σ_pos] : r < r+p.σ) hr' hJ
    (fun _ => hd) μ (fun _ => f) (fun _ => hb.mono (by norm_num))
  exact ⟨ν,hν,hs (),hl ()⟩

lemma variance (hk : 2 ≤ K) (hr : 0.12 ≤ r) (hn : Change μ ν 1) (hb : Bdd ν y 1)
    (hs : Scalar μ K (r-p.σ/2) y)
    (hm : Mixed μ K (r-p.σ/2) y (fun _ (_ : Unit) => 1))
    (hv : 4*p.δ^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2)) :
    p.δ^2 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) := by
  have hz : vnorm (mean ν y) ≤ 1 := (vnorm_mean ν y).trans (ν.E_le_of_forall_le hb)
  have h₁ := q.mean_shift hk hr hn (hs _ (Op.one U).small)
  simp only [quad_one] at h₁
  have h₂ := q.mean_shift hk hr hn (tails_linear hm hz)
  have h₃ : K^(-p.σ/3) ≤ p.δ^2 := by
    have hh : 1 ≤ 10^4*(8*p.H)^2 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith [q.H_ge]))
    exact (le_mul_of_one_le_left (by positivity) hh).trans (le_min_iff.mp q.stable).1
  have he := hv.trans (centered_min μ y (mean ν y))
  rw [centered_formula] at he ⊢
  linarith only [he,h₃,(abs_le.mp h₁).1,(abs_le.mp h₂).2]

/-- Recenter the image after restriction. Concentration controls its change
of variance using the new mean as a single fixed test of the old law. -/
theorem restrict_image (hk : 2 ≤ K) (hr : 0.12 ≤ r) (hs : Scalar μ K r f)
    (hm : Mixed μ K r f (fun _ (_ : Unit) => 1)) (ho : Observable μ f (4*p.H) y)
    (he : μ.E (fun x => vnorm (y x)^2) ≤ 1/4)
    (hv : 4*p.δ^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2)) :
    ∃ ν, Change μ ν 1 ∧ Bdd ν y 1 ∧ Scalar ν K (r-p.σ) y ∧
      Mixed ν K (r-p.σ) y (fun _ (_ : Unit) => 1) ∧
      p.δ^2 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) := by
  obtain ⟨ν,hn,hb⟩ := restrict_unit he
  obtain ⟨hs',hm'⟩ := q.image_bounds hk hs hm ho
  exact ⟨ν,hn,hb,fun A hA => q.recenter hk hn (hs' A hA),
    fun A hA => q.recenter hk hn (hm' A hA),q.variance hk hr hn hb hs' hm' hv⟩

theorem restrict (hk : 2 ≤ K) (hr : 0.12 ≤ r) (_hr' : r ≤ 0.20) (_hb : Bdd μ f 1)
    (hs : Scalar μ K r f) (hm : Mixed μ K r f (fun _ (_ : Unit) => 1))
    (ho : Observable μ f (4*p.H) y) (he : μ.E (fun x => vnorm (y x)^2) ≤ 1/4)
    (hv : 4*p.δ^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2)) :
    ∃ ν, Change μ ν 1 ∧ Bdd ν y 1 ∧ Scalar ν K (r-p.σ) y ∧
      Mixed ν K (r-p.σ) y (fun _ (_ : Unit) => 1) ∧
      p.δ^2 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) :=
  q.restrict_image hk hr hs hm ho he hv

end Checks

#print axioms Checks.regular
#print axioms Checks.restrict

end LogRank.TangentBudget
