module
public import LogRank.TangentArity.Compare
public import LogRank.ScaleModel.Refresh

/-!
# The low spectral part

We condition on a violation at the desired threshold and regularize
only the selected external direction. A single change-of-law estimate
on the original scalar tests is enough. This avoids a fourth moment
and does not require vector-valued concentration for the program.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open TangentStates

variable {X V Z Y : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y]
  {μ ν : Law X} {a : Signal μ V} {T : Matrix (Z × Y) V ℝ}
  {k P c r δ M D : ℝ} {L m : ℕ}

structure LowParams (V Z : Type) [Fintype V] [Fintype Z]
    (k P c r δ M D : ℝ) (L m : ℕ) : Prop where
  reg : RegBudget k D (1/16) (1/8) 1 L
  level : 384 ≤ log k
  count : 1 ≤ m
  left : (Fintype.card Z:ℝ) ≤ (k^(1/16:ℝ))^D
  right : (Fintype.card V:ℝ) ≤ (k^(1/16:ℝ))^(D*m)
  compare : exponent D ≤ log (k^(1/16:ℝ))
  scale : (2*(m:ℝ))^(exponent D) ≤ M
  budget : M ≤ (k^(1/16:ℝ))^(4*(D+1))
  error : c*(r*P^2) + P^6*(2*k^(-(1/6:ℝ))) ≤ δ^2 * ((P^2)^2*(1/M))
  threshold : (P^2)^2 * M^(-TangentStates.rate D) < δ^4
  mark : 0 < P
  positive : 0 < δ
  front : 0 ≤ c
  rows : 0 ≤ r

lemma level_lower (hk : 2 ≤ k) (hl : 384 ≤ log k) : 2 ≤ k^(1/16:ℝ) := by
  rw [rpow_def_of_pos (by linarith only [hk] : 0 < k)]
  exact le_trans (by linarith only [hl]) (add_one_le_exp _)

lemma double_cost (hk : 2 ≤ k) (hl : 384 ≤ log k) :
    k^(1/8:ℝ) + k^(1/8:ℝ) ≤ k^(1/2:ℝ) := by
  have hp : 0 < k := by linarith
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (level_lower hk hl)
    (by positivity : 0 ≤ k^(1/8:ℝ))).trans ?_
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

lemma choose_hit (h : ∀ x, 0 < ν x → ¬ Op (block T (a.v x)) δ) (hd : 0 < δ) :
    ∃ b : Signal ν Z, ∀ x, 0 < ν x → Hit T δ (a.v x) (b.v x) := by
  have hw (x : X) : ∃ z, 0 < ν x → z ⬝ᵥ z = 1 ∧ Hit T δ (a.v x) z := by
    by_cases hx : 0 < ν x
    · obtain ⟨z,hz,hh⟩ := witness hd (h x hx)
      exact ⟨z,fun _ => ⟨hz,hh⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose z hz using hw
  exact ⟨⟨z,fun x hx => (hz x hx).1⟩,fun x hx => (hz x hx).2⟩

theorem low (h : LowParams V Z k P c r δ M D L m) (hreg : Regularization L)
    (hc : Scalar μ k 1 a.v) (hT : Op T P) (hR : RowCap T r) (hF : Flat a T c) :
    μ.prob (fun x => ¬ Op (block T (a.v x)) δ) ≤ exp (-(k^(1/8:ℝ))) := by
  by_contra! hu
  obtain ⟨ν,hν,he⟩ := Shift.on_set hu.le
  obtain ⟨z,hz⟩ := choose_hit he h.positive
  have hh := level_lower h.reg.hK h.level
  have hx := h.left.trans (rpow_le_rpow (by positivity)
    (rpow_le_self_of_one_le (by linarith only [h.reg.hK]) (by norm_num)) (by linarith only [h.reg.hD]))
  obtain ⟨ρ,hρ,hs,_⟩ := refresh_one hreg h.reg le_rfl hx (unit z)
  have ht := hν.step hρ (double_cost h.reg.hK h.level)
  let b := relaw z hρ.change
  have hb (x : X) (hy : 0 < ρ x) : Hit T δ (a.v x) (b.v x) :=
    hz x (hρ.support hy)
  have hb' : b.ensemble.Cap 2 1 (k^(1/16:ℝ)) := cap hs
  exact no_hits hF h.reg.hK h.level hc ht.change hT h.mark hR h.rows h.front h.positive b hb
    (comparison _ _ h.reg.hD hh h.count h.compare h.left h.right hb' h.scale h.budget)
    h.error h.threshold

end LogRank.TangentArity.Cut

