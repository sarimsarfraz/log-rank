module

public import LogRank.ScaleAdvance.Fit

/-!
# Stability of a guarded word comparison under changes of its real fields
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function

variable {X V Z L W : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype W]
  {μ ν : Law X} {B ε δ δ' c : ℝ}
  {H H' : Fields L V X Z} {m : ℕ}

lemma swap_error {f g : X → Z → ℝ} (he : Bdd μ (f-g) ε) :
    Bdd μ (g-f) ε := by
  rw [← neg_sub f g]
  intro x hx
  rw [Pi.neg_apply,ScaleModel.vnorm_neg]
  exact he x hx

structure Near (μ : Law X) (H H' : Fields L V X Z) (B ε : ℝ) : Prop where
  left : ∀ t, t.valid → Bdd μ (H.eval t) B
  right : ∀ t, t.valid → Bdd μ (H'.eval t) B
  error : ∀ t, t.valid → Bdd μ (H.eval t-H'.eval t) ε

lemma Near.symm (h : Near μ H H' B ε) : Near μ H' H B ε :=
  ⟨h.right,h.left,fun t ht => swap_error (h.error t ht)⟩

lemma Near.shift (h : Near μ H H' B ε) (hc : Shift μ ν c) : Near ν H H' B ε :=
  ⟨fun t ht => (h.left t ht).shift hc,fun t ht => (h.right t ht).shift hc,
    fun t ht => (h.error t ht).shift hc⟩

lemma Near.compare {g : Guard L V Z} {P : Formal L V W Z} {t : Role L V}
    (h : Near μ H H' B ε) (hp : comparison g μ H P m t δ)
    (hb : 1 ≤ B) (he : 0 ≤ ε) (hd : wordLoss m B * ε + δ ≤ δ') :
    comparison g μ H' P m t δ' := by
  intro I J _ _ _ _ hm a b ha ha' hn hn' A hA hg
  have hs : |observed μ H A a b - observed μ H' A a b| ≤ wordLoss m B * ε :=
    ScaleTerminal.scaled_change (U := fun _ : I => Z) (V := fun _ : J => Z)
      (u := H.eval ∘ a) (u' := H'.eval ∘ a) (v := H.eval ∘ b) (v' := H'.eval ∘ b)
      hA hm hb he (fun i => h.left _ (ha i)) (fun i => h.right _ (ha i))
      (fun j => h.left _ (ha' j)) (fun j => h.right _ (ha' j))
      (fun i => h.error _ (ha i)) (fun j => h.error _ (ha' j))
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ (observed μ H A a b) _).trans
    ((add_le_add hs (hp hm a b ha ha' hn hn' A hA hg)).trans hd)

variable {b : Step} {w : Work} {C : Chart X Z b.p} {T : Tape X Z b.p}
  {f r g : X → Z → ℝ} {D : Scenario (b := b.replacement w) T C}

lemma Fitted.near (s : Fitted b w μ T C f r D) (h : NumericStep replacementCheck b w)
    (hn : Shift μ ν c) (he : Bdd ν (D.baseValue-g) w.τ)
    (hb : Bdd ν g (b.start.B+3+b.M*b.B₀)) :
    Near ν ⟨f,g,C.map,T.recorded r⟩ D.fields b.B₁ (2*w.τ) := by
  have ht : 0 ≤ 2*w.τ := by linarith only [h.hτ]
  have hr (t : Role T.Labels C.H) (hv : t.valid) : Bdd ν (D.fields.eval t) b.B₁ :=
    (s.valid.bdd (factor_le b) hv).shift hn
  refine ⟨?_,hr,?_⟩
  · intro t hv
    cases t with
    | F => exact (s.source.shift hn).mono (by linarith only [output_ge b])
    | G => exact hb.mono (margin b)
    | fixed y => exact hr (.fixed y) hv
    | old i =>
      have hi := hr (.old i) hv
      change Bdd ν (T.recorded D.low.f i) b.B₁ at hi
      rw [s.retained] at hi
      exact hi
  have hz (u : X → Z → ℝ) : Bdd ν (u-u) (2*w.τ) := by
    rw [sub_self]
    intro x _
    simpa using ht
  intro t _
  cases t with
  | F => exact s.error.shift hn
  | G => exact (swap_error he).mono (by linarith only [h.hτ])
  | fixed y => exact hz (fun x => C.map x *ᵥ y)
  | old i =>
    change Bdd ν (T.recorded r i - T.recorded D.low.f i) _
    rw [s.retained]
    exact hz _

end LogRank.ScaleAdvance
