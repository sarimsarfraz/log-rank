module

public import LogRank.ScaleAdvance.Fit

/-!
# Aggregating the dictionary fit and lowering the dimension of the base field
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function

open ScaleCuts
variable {b : Step} {w : Work} {X Z : Type} [Fintype X] [Fintype Z]
  {μ ν : Law X} {C : Chart X Z b.p} {T : Tape X Z b.p}
  {f r : X → Z → ℝ} {D : Scenario (b := b.replacement w) T C} {c : ℝ}

lemma expression {a : ReplaceData} {Y : Piece X Z a.p} (h : Y.Valid μ a) :
    Expressed μ a.p Y.f a.d a.e a.P a.S :=
  ⟨Y.U,Y.H,_,_,Y.A,Y.u,Y.h,h.low,h.high,h.unit,h.last,
    fun x hx => ⟨h.caps x hx,h.eq x hx⟩⟩

lemma Fitted.mixture (s : Fitted b w μ T C f r D)
    (h : NumericStep replacementCheck b w) :
    Expressed μ (b.p+b.q) (fun x => b.B₀ • C.map x *ᵥ D.w x) w.d₂ w.e₂ w.P₂ w.S₂ := by
  have hω := h.hω
  have hn : 1 ≤ w.N := count_ge _ _ _
  have hm := w.a.aggregate s.mix (by positivity) hn le_rfl
  rw [h.arity] at hm
  have hc := (compose s.chart hm h.mix).smul b.B₀
  rw [abs_of_pos (scale_pos b)] at hc
  have hp := b.start.hP
  have hs := w.a.hS
  exact hc.mono h.mixDim h.mixHigh h.mixCap (by positivity) h.mixSlope

lemma Fitted.base_expression (s : Fitted b w μ T C f r D)
    (h : NumericStep replacementCheck b w) :
    Expressed μ (b.p+b.q) D.baseValue (2*w.d₂) (2*w.e₂) (2*w.P₂) (w.S₂*2) := by
  have hs := b.start.hS.trans h.S₁
  have he := (expression s.valid.Y).pad hs (Nat.le_add_right b.p b.q)
  have he' := he.mono h.dim₂ h.high₂ h.cap₂
    (mul_nonneg (zero_le_one.trans hs) (by norm_num)) h.slope₂
  have hd : 0 ≤ w.d₂ := by
    obtain ⟨_,_,_,_,_,_,q⟩ := h.comparison
    exact (add_nonneg (zero_le_one.trans q.hd) zero_le_one).trans h.dim₂
  have hb : 0 ≤ w.e₂ := zero_le_one.trans ((high_dim h).trans h.high₂)
  have hp : 0 ≤ w.P₂ := (mul_nonneg (zero_le_one.trans (padFactor_one _))
    (zero_le_one.trans (b.start.hP.trans h.P₁))).trans h.cap₂
  exact he'.add (s.mixture h) hd hb hp (zero_le_one.trans h.S₂)

/-- Compression on the new law can use the already aggregated expression. -/
lemma lower (h : NumericStep replacementCheck b w) (s : Fitted b w μ T C f r D)
    (hn : Shift μ ν c) :
    ∃ (ρ : Law X) (g : X → Z → ℝ), Shift ν ρ (b.s.K^(4*base)) ∧
      Expressed ρ b.p g (b.finish.W*b.l) (b.finish.W*b.t) b.finish.P b.finish.S ∧
      Bdd ρ (D.baseValue-g) w.τ ∧ Bdd ρ g (b.start.B+3+b.M*b.B₀) := by
  obtain ⟨ρ,g,hρ,he,hg⟩ := h.compress₂ s.valid.output ((s.base_expression h).shift hn)
  refine ⟨ρ,g,hρ,hg.mono h.dim h.high h.cap (zero_le_one.trans b.finish.hS) le_rfl,he,?_⟩
  have ht := (s.bound.shift (hn.trans hρ)).sub he
  rw [sub_sub_cancel] at ht
  exact ht.mono (by linarith only [h.hτ'])

end LogRank.ScaleAdvance
