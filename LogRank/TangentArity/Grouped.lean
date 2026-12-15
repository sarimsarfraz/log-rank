module
public import LogRank.TangentArity.Interpolation
public import LogRank.TangentArity.Grouping
public import LogRank.TangentTaylor.Main

/-!
# Grouping the diffuse slots

The same net of high directions serves all orders. The low directions
may vary with the mark. Stopping the expansion after the prescribed
number of low slots keeps the loss polynomial at each order.
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer CubePower
open ScaleModel hiding word jet
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {m n p E m₀ L Lr : ℕ} {S k q C D Z : ℝ}

open Transport

lemma empty_pair (f : (A → I) → ℂ) (x : I → ℂ) :
    jet f ∅ x ⬝ᵥ word x = poly f x :=
  jet_empty f x x

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

set_option maxHeartbeats 600000 in
theorem outcome :
    Usual μ q 10000 (fun x =>
      let w := lift (F *ᵥ u.v x)
      let H := 10^4*√S*Z^2
      Pure w H ∧ JetBound w H (S^1000)) := by
  let e := splitNet u h.g.room h.g.inverse (h.count.trans h.g.size)
    (h.ready.1.mono h.g.cap)
  have h₀ := Usual.every (F:=fun i => GridGood u F p S Z (e.w i))
    h.g.room (by decide : 100 ≤ 19994) e.size (fun i => h.at_point (e.unit i))
  have h₁ := h₀.and (h.remainder.weaken h.g.room (by decide)) h.g.room
  refine (h₁.weaken h.g.room (by decide : 10000 ≤ 19993)).mono fun x hx he => ?_
  let f := lift (F *ᵥ u.v x)
  let H := 10^4*√S*Z^2
  have hp (v : Ball I) (R : Finset A) (w : Words I R → ℂ) (hw : cnorm w ≤ 1) :
      ‖jet f R v.val ⬝ᵥ w‖ ≤ H*(S^1000)^R.card := by
    rcases lt_or_ge R.card p with hr|hr
    · obtain ⟨a,b,y,z,ha,hb,hs,hy,hz,hv,j,hj⟩ := e.split v.val v.property
      have hi := h.interpolate hx hy (e.unit j) hj hz (he.1 j)
      have ht := he.2 z hz
      exact taylor_expansion h.g.order h.g.base h.g.z h.count v.property hy hz.1 ha hb hs hv
        hi ht R hr w hw
    exact h.large_jet hx R hr _ v.property w hw
  refine ⟨fun v => ?_,fun R _ v => cnorm_dual_bound (hp v R)⟩
  have ht := hp v ∅ (word v.val) (word_unit v.property)
  rw [empty_pair,card_empty,pow_zero,mul_one] at ht
  exact ht

end Trial

theorem grouping : Grouping := by
  intro X I _ _ _ μ u m n p E m₀ L Lr S k q C D Z g hn hi hs F hf
  have hh : Trial u F m n p E m₀ S k q C D Z L Lr := by
    refine ⟨g,?_,?_,hi,hs,hf⟩
    · rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
      exact g.count
    rw [Fintype.card_option,Fintype.card_fin]
    exact hn
  exact hh.outcome

end LogRank.TangentArity.Cut

#print axioms LogRank.TangentArity.Cut.grouping
