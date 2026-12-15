module
public import LogRank.PPTMeasure.Interpolation

/-! Derivative at the origin controlled by the two vertical edges. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Measure
open Entropy Matrix Finset Block
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}


def delta (μ : Law X) (p : X → Law K) (G : State (X × K)) (z : ℂ) (x : X) : ℂ :=
  let A := col G z x
  (cost (p x) * (Aᴴ*A)).trace + (Aᴴ * logObserved μ G z x * A).trace +
    (Aᴴ * G.logM * A).trace

lemma analytic (μ : Law X) (p : X → Law K) (G : State (X × K)) (z : ℂ) (x : X) :
    Jet (value μ p G z x) (delta μ p G z x) := by
  have e := (((((reference_flow (p x)).mul_const (col G z x)ᴴ).mul
    (observed_flow μ G z x)).mul G.analytic).mul_const (col G z x)).tr
  rw [reference_zero,Matrix.one_mul,G.cp_zero,Matrix.mul_one,
    Matrix.mul_assoc (cost (p x)),support,Matrix.add_mul,Matrix.add_mul,
    Matrix.mul_assoc (cost (p x)),trace_add,trace_add] at e
  exact e

lemma strip {f : ℂ → ℂ} {m : ℝ} {d : ℂ} (hf : Jet f d) (h₀ : f 0 = m)
    (hl : ∀ a : ℂ, a.re = 0 → ‖f a‖ ≤ m)
    (hr : ∀ a : ℂ, a.re = 1/2 → ‖f a‖ ≤ m) : d.re ≤ 0 := by
  let g (a : ℂ) := f a - (m : ℂ)
  have aux {a : ℂ} (h : ‖f a‖ ≤ m) : (g a).re ≤ 0 := by
    rw [show g a = f a - (m : ℂ) from rfl,Complex.sub_re,Complex.ofReal_re]
    exact sub_nonpos.mpr ((Complex.re_le_norm _).trans h)
  refine PPTStrip.boundary_deriv (f := g) (hf.entire.sub (differentiable_const _))
    ?_ (fun a ha => add_nonpos (aux (hl a ha)) (aux (hl (conj a) ha)))
    (fun a ha => add_nonpos (aux (hr a ha)) (aux (hr (conj a) ha)))
    (by simp [g,h₀]) (hf.deriv.sub_const (m : ℂ))
  obtain ⟨M,hM⟩ := hf.bounded
  refine ⟨M-m,fun a ha => ?_⟩
  exact sub_le_sub ((Complex.re_le_norm _).trans (hM a ha)) le_rfl

variable {z a : ℂ} (h : Good μ p G) (hz : z.re = 1/2)
include h hz

lemma delta_nonpos (x : X) : (delta μ p G z x).re ≤ 0 :=
  strip (analytic _ _ _ _ _) (initial h hz x) (fun _ ha => left h hz ha x)
    (fun _ ha => right h hz ha x)

end LogRank.PPT.Measure
