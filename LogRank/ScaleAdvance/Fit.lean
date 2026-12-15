module

public import LogRank.ScaleAdvance.Value

/-!
# Fitting the unit input and building a scenario for the affine comparison
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function

variable {b : Step} {w : Work} {X Z : Type} [Fintype X] [Fintype Z]
  {μ : Law X} {C : Chart X Z b.p} {T : Tape X Z b.p}
  {f r Y : X → Z → ℝ} {v : X → C.H → ℝ}

/-- The chart retains its original caps. The two ordinary fields additionally
have the common caps allowed at the comparison stage. -/
structure Fitted (b : Step) (w : Work) (μ : Law X) (T : Tape X Z b.p)
    (C : Chart X Z b.p) (f r : X → Z → ℝ)
    (D : Scenario (b := b.replacement w) T C) : Prop where
  valid : D.Valid μ
  retained : D.low.f = r
  source : Bdd μ f b.start.B
  chart : C.Valid μ b.d b.start.P b.start.S b.M
  error : Bdd μ (f-D.full) (2*w.τ)
  bound : Bdd μ D.baseValue (b.start.B+2+b.M*b.B₀)
  mix : (w.a.unit X C.H).Mix μ (4/w.ω) (Dictionary.count 1 (4/w.ω) w.ω) D.w
  orth : w.a.Orthogonal μ D.r (b.s.K^b.rate) w.ω
  cov : ∀ ν : Law X, Shift μ ν (b.s.K^b.rate) →
    ∃ Γ : Mat C.H, Γ.PosSemidef ∧ Γ.trace ≤ 5 ∧
      let Δ := Γ - (second ν D.r + moment ν D.r D.w + moment ν D.w D.r)
      Δ.PosSemidef ∧ Δ.trace ≤ 2*w.ω

lemma fit (h : NumericStep replacementCheck b w)
    (s : Prepared b w μ C f Y v) (hZ : (Fintype.card Z:ℝ) ≤ b.z)
    (ht : Fintype.card T.D ≤ b.n)
    (hc : ∀ i, (T.entry i).Valid μ b.d b.start.P b.start.S b.M)
    (hr : Expressed μ b.p r b.d 1 b.start.P b.start.S) (hu : Bdd μ r 1) :
    ∃ (ν : Law X) (D : Scenario (b := b.replacement w) T C),
      Shift μ ν (b.s.K^(b.rate+b.gap)) ∧ Fitted b w ν T C f r D := by
  have hk := b.s.hk0
  obtain ⟨ν,y,hν,hm,hv,hy,hfit⟩ := (w.a.unit X C.H).residual_fit
    w.a.contractive s.unit h.hω h.hω' (by positivity : 0 ≤ b.s.K^b.rate)
  have ss := s.shift hν
  obtain ⟨D₀,h₀,e₀⟩ := retained h (hr.shift hν) (hu.shift hν)
  obtain ⟨D₁,h₁,e₁⟩ := piece (a := b.replacement w) ss.field (ss.bound h)
  let D : Scenario (b := b.replacement w) T C := ⟨D₁,D₀,v-y,y⟩
  have hfull : D.full = fun x => Y x + b.B₀ • C.map x *ᵥ v x := by
    funext x
    simp only [D,Scenario.full,Pi.sub_apply,sub_add_cancel,e₁]
    rfl
  have hbase : D.baseValue = fun x => Y x + b.B₀ • C.map x *ᵥ y x := by
    funext x
    simp only [D,Scenario.baseValue,e₁]
    rfl
  have hb : Bdd ν D.baseValue (b.start.B+2+b.M*b.B₀) := hbase.symm ▸ ss.base h hv
  refine ⟨ν,D,hν.mono h.fitCost,?_,e₀,ss.source,ss.chart,?_,hb,hm,
    fun ρ hρ => (hfit ρ hρ).1,fun ρ hρ => (hfit ρ hρ).2⟩
  · refine ⟨ht.trans b.hm,hZ,ss.input,chart_widen h ss.chart,
      fun i => chart_widen h (chart_shift (hc i) hν),h₁,h₀,hv,hy,?_,?_,?_⟩
    · change Bdd ν (v-y+y) 1
      rw [sub_add_cancel]
      exact ss.unit
    · rw [hfull]
      exact (ss.full h).mono (output_ge b)
    exact hb.mono (show b.start.B+2+b.M*b.B₀ ≤ b.B₁ by linarith only [margin b])
  rw [hfull]
  exact ss.error

end LogRank.ScaleAdvance
