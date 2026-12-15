module

public import LogRank.ScaleAdvance.Bounds

/-!
# The corrected chart and first compression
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
  {μ ν : Law X} {C : Chart X Z b.p} {f Y : X → Z → ℝ}
  {v : X → C.H → ℝ}

/-- Data after correcting the active coefficient and compressing the fitted part. -/
structure Prepared (b : Step) (w : Work) (μ : Law X) (C : Chart X Z b.p)
    (f Y : X → Z → ℝ) (v : X → C.H → ℝ) : Prop where
  chart : C.Valid μ b.d b.start.P b.start.S b.M
  input : (Fintype.card C.H:ℝ) ≤ b.e
  field : Expressed μ b.p Y w.d₁ w.e₁ w.P₁ w.S₁
  unit : Bdd μ v 1
  source : Bdd μ f b.start.B
  error : Bdd μ (f - fun x => Y x + b.B₀ • C.map x *ᵥ v x) (2*w.τ)

lemma Prepared.shift {c : ℝ} (h : Prepared b w μ C f Y v) (hc : Shift μ ν c) :
    Prepared b w ν C f Y v :=
  ⟨chart_shift h.chart hc,h.input,h.field.shift hc,h.unit.shift hc,h.source.shift hc,
    h.error.shift hc⟩

lemma first (h : NumericStep replacementCheck b w)
    (hZ : (Fintype.card Z:ℝ) ≤ b.z)
    (hf : Expressed μ b.p f b.d b.e b.start.P b.start.S)
    (hb : Bdd μ f b.start.B) :
    ∃ (ν : Law X) (C : Chart X Z b.p) (Y : X → Z → ℝ) (v : X → C.H → ℝ),
      Shift μ ν (b.s.K^(12*base)+b.s.K^(4*base)) ∧ Prepared b w ν C f Y v := by
  obtain ⟨U,H,_,_,A,u,z,hU,hH,hu,hz,ha⟩ := hf
  have hv : Bdd μ (value A u z) b.start.B := by
    intro x hx
    simpa only [value,← (ha x hx).2] using hb x hx
  obtain ⟨ρ,F,t,y,hρ,_,hF,ht,hy,he⟩ :=
    h.correction hU hH hZ hu hz (fun x hx => (ha x hx).1) hv
  let C : Chart X Z b.p := ⟨U,H,inferInstance,inferInstance,F,u⟩
  have hc : C.Valid ρ b.d b.start.P b.start.S b.M :=
    ⟨hU,hu.shift hρ,fun x hx => (hF x hx).1,fun x hx => (hF x hx).2⟩
  obtain ⟨ν,Y,hν,hY,hY'⟩ := h.compress₁ hZ (compose hc hy h.S₀)
  have hS := zero_le_one.trans (b.start.hS.trans h.S₁)
  have ht' : Bdd ρ (b.B₀⁻¹ • t) 1 := by
    change Bdd ρ t b.B₀ at ht
    simpa only [abs_of_pos (inv_pos.mpr (scale_pos b)),inv_mul_cancel₀ (scale_pos b).ne']
      using ht.smul b.B₀⁻¹
  have hs := hρ.trans hν
  refine ⟨ν,C,Y,b.B₀⁻¹ • t,hs,chart_shift hc hν,hH,
    hY'.mono h.dim₁ h.high₁ h.cap₁ hS le_rfl,ht'.shift hν,hb.shift hs,?_⟩
  intro x hx
  have hsum := ((he.shift hν).add hY) x hx
  change vnorm (f x - (Y x + b.B₀ • atPower F (u x) *ᵥ (b.B₀⁻¹ • t x))) ≤ _
  rw [(ha x (hs.support hx)).2,Matrix.mulVec_smul,smul_inv_smul₀ (scale_pos b).ne',two_mul]
  simp only [Pi.add_apply,Pi.sub_apply,value,Chart.map,C] at hsum
  exact (show atPower A (u x) *ᵥ z x - (atPower F (u x) *ᵥ t x + atPower F (u x) *ᵥ y x) +
    (atPower F (u x) *ᵥ y x - Y x) =
    atPower A (u x) *ᵥ z x - (Y x + atPower F (u x) *ᵥ t x) by abel) ▸ hsum

end LogRank.ScaleAdvance
