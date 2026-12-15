module

public import LogRank.ScaleIteration.Project

/-!
# Placing a bounded vector in either input of a homogeneous expression
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

variable {X Z : Type} [Fintype X] [Fintype Z] {μ : Law X} {f : X → Z → ℝ}
  {d e P S : ℝ} {p : ℕ}

/-- The last input can carry the entire field, leaving the repeated input scalar. -/
lemma in_last (h : Bdd μ f 1) (hd : 1 ≤ d) (he : (Fintype.card Z : ℝ) ≤ e)
    (hp : 4^p ≤ P) (hs : 1 ≤ S) : Expressed μ p f d e P S := by
  let ι : Z → Word Unit p × Z := fun z => (fun _ => (),z)
  have hj : Injective ι := fun _ _ hh => congrArg Prod.snd hh
  let u : Unit → ℝ := fun _ => 1
  have hu : vnorm u ≤ 1 := by simp [u,vnorm,dotProduct]
  refine ⟨Unit,Z,inferInstance,inferInstance,(push ι)ᵀ,fun _ => u,f,by simpa using hd,
    he,fun _ _ => hu,h,fun x _ => ⟨?_,?_⟩⟩
  · have h₁ := (Op.push hj).transpose.caps (p := p) hu hs
    rw [mul_one] at h₁
    exact h₁.mono ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) ≤ 4) p).trans hp) (zero_le_one.trans hs) le_rfl
  rw [atPower,slice_apply]
  funext z
  simp [push_tr_apply,ι,prodVec,power_apply,u]

def encodeSlot (p : ℕ) (z : Z) : Word (Option Z) (p+1) × Unit :=
  (Fin.cons (some z) (fun _ => none),())

omit [Fintype Z] in
lemma encodeSlot_injective (p : ℕ) : Injective (encodeSlot (Z := Z) p) := by
  intro z w h
  simpa [encodeSlot] using congrArg (fun t : Word (Option Z) (p+1) × Unit => t.1 0) h

lemma slot_extract (p : ℕ) (x : Z → ℝ) :
    atPower ((2:ℝ)^(p+1) • (push (encodeSlot (Z := Z) p))ᵀ) (padVec x) *ᵥ
      (fun _ : Unit => 1) = x := by
  rw [atPower,slice_apply,smul_mulVec]
  funext z
  rw [Pi.smul_apply,push_tr_apply,smul_eq_mul,prodVec,encodeSlot,power_apply,
    Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,padVec,prod_const,card_univ,Fintype.card_fin,
    one_div,inv_pow,mul_one,pow_succ]
  field_simp

/-- A retained low field can be read from the first slot of a padded power.
The other slots contribute only the scalar normalization. -/
lemma in_power (h : Bdd μ f 1) (hd : (Fintype.card Z:ℝ)+1 ≤ d) (hn : 1 ≤ p)
    (hp : 4^p ≤ P) (hs : 1 ≤ S) : Expressed μ p f d 1 P S := by
  cases p with
  | zero => omega
  | succ p =>
    let A : Coeff (p+1) (Option Z) Unit Z := (2:ℝ)^(p+1) • (push (encodeSlot p))ᵀ
    have ha : Op A (2^(p+1)) := by
      simpa only [A,mul_one] using (Op.push (encodeSlot_injective (Z := Z) p)).transpose.scale
        (show 0 ≤ (2:ℝ)^(p+1) by positivity)
    refine ⟨Option Z,Unit,inferInstance,inferInstance,A,fun x => padVec (f x),
      fun _ _ => 1,by simpa using hd,by simp,fun x hx => padVec_unit (h x hx),
      fun _ _ => by simp [vnorm,dotProduct],?_⟩
    intro x hx
    have hc := ha.caps (padVec_unit (h x hx)) hs
    rw [← mul_pow,show (2:ℝ)*2 = 4 by norm_num] at hc
    exact ⟨hc.mono hp (zero_le_one.trans hs) le_rfl,(slot_extract p (f x)).symm⟩

end LogRank.ScaleIteration
