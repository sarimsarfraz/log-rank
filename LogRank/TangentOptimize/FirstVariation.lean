module
public import LogRank.TangentOptimize.Slope
public import LogRank.TangentOptimize.Maximum

/-! The first variation at a pointwise optimizer, including the logarithmic term. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {H ρ : ℝ} {u t : Y → ℝ} {x : V → ℝ} {v : Z → ℝ}
    {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {P : Matrix Z V ℝ} {c : Z → ℝ}


lemma charge_deriv {f : ℝ → Z → ℝ} {w : Z → ℝ} (hf : HasSlope f w) (H : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (fun t => charge H ρ (f t))
      ((2*(f 0 ⬝ᵥ w) / radial ρ (f 0))/(2*H^2)) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (ρ^2)).fun_add hf.normSq
  rw [zero_add] at h
  have hh := ((h.log (radial_pos hρ _).ne').fun_sub (hasDerivAt_const (0:ℝ)
    (log (ρ^2)))).div_const (2*H^2)
  rw [sub_zero] at hh
  exact hh

lemma objective_deriv (u : Y → ℝ) (Q : Matrix Y (V × V) ℝ)
    (F : Matrix Y V ℝ) (P : Matrix Z V ℝ) (c : Z → ℝ) (H : ℝ) (hρ : 0 < ρ)
    (x w : V → ℝ) :
    HasDerivAt (fun t : ℝ => objective u Q F P c H ρ (x+t • w))
      ((u-polynomial Q F x) ⬝ᵥ (jac Q F x *ᵥ w) - 2*(x ⬝ᵥ w)/(2*H^2) -
        (2*((P *ᵥ x-c) ⬝ᵥ (P *ᵥ w))/radial ρ (P *ᵥ x-c))/(2*H^2)) 0 := by
  have h := HasSlope.line x w
  have ha := (h.map P).sub (HasSlope.const c)
  rw [sub_zero] at ha
  have ht := (((h.poly Q F).score_deriv u).fun_sub (h.normSq.div_const (2*H^2))).fun_sub
    (charge_deriv ha H hρ)
  simp only [zero_smul,add_zero] at ht
  exact ht

lemma stationary (hH : 0 < H) (hρ : 0 < ρ)
    (hm : ∀ y, objective u Q F P c H ρ y ≤ objective u Q F P c H ρ x) :
    H^2 • ((jac Q F x)ᵀ *ᵥ (u - polynomial Q F x)) =
      x + (radial ρ (P *ᵥ x-c))⁻¹ • (Pᵀ *ᵥ (P *ᵥ x-c)) := by
  ext i
  let w : V → ℝ := Pi.single i (1:ℝ)
  have h : IsLocalMax (fun t : ℝ => objective u Q F P c H ρ (x+t • w)) 0 :=
    Filter.Eventually.of_forall fun t => by simpa using hm (x+t • w)
  have hh := h.hasDerivAt_eq_zero (objective_deriv u Q F P c H hρ x w)
  rw [mv_dot,mv_dot] at hh
  simp only [w,dotProduct_single,mul_one] at hh
  have hp := radial_pos hρ (P *ᵥ x-c)
  rw [Pi.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  field_simp at hh ⊢
  linarith

end LogRank.TangentOptimize
