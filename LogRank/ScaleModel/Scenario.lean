module
public import LogRank.ScaleModel.Observable
public import LogRank.ScaleModel.Advance

/-! Values in the replacement comparison and their common bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine

structure Piece (X Z : Type) (p : ℕ) extends Chart X Z p where
  h : X → H → ℝ
  f : X → Z → ℝ

variable {X Z : Type} [Fintype X] [Fintype Z] {μ ν : Law X} {s : Stage}
  {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {G R τ δ κ ε c : ℝ}

namespace Piece

structure Valid {p : ℕ} (D : Piece X Z p) (μ : Law X) (b' : ReplaceData) : Prop where
  low : (Fintype.card D.U:ℝ) ≤ b'.d
  high : (Fintype.card D.H:ℝ) ≤ b'.e
  unit : Bdd μ D.u 1
  last : Bdd μ D.h 1
  caps : ∀ x, 0 < μ x → Caps D.A (D.u x) b'.P b'.S
  eq : ∀ x, 0 < μ x → D.f x = D.map x *ᵥ D.h x
  bound : Bdd μ D.f b'.B₁

end Piece

structure Scenario (T : Tape X Z b.p) (C : Chart X Z b.p) where
  Y : Piece X Z b.p
  low : Piece X Z b.p
  r : X → C.H → ℝ
  w : X → C.H → ℝ

namespace Scenario
variable (D : Scenario T C)

def full (x : X) := D.Y.f x + b.B₀ • C.map x *ᵥ (D.r x+D.w x)
def baseValue (x : X) := D.Y.f x + b.B₀ • C.map x *ᵥ D.w x

def fields : Fields T.Labels C.H X Z :=
  ⟨D.full,D.baseValue,C.map,T.recorded D.low.f⟩

def normalized (t : Role T.Labels C.H) (x : X) := b.B₁⁻¹ • D.fields.eval t x

structure Valid (μ : Law X) : Prop where
  count : Fintype.card T.D ≤ b.m
  output : (Fintype.card Z:ℝ) ≤ b.z
  input : (Fintype.card C.H:ℝ) ≤ b.h
  chart : C.Valid μ b.d b.P b.S b.s.bound
  records : ∀ i, (T.entry i).Valid μ b.d b.P b.S b.s.bound
  Y : D.Y.Valid μ b
  low : D.low.Valid μ b
  residual : Bdd μ D.r 1
  fit : Bdd μ D.w 2
  combined : Bdd μ (D.r+D.w) 1
  actual : Bdd μ D.full b.B₁
  baseValue : Bdd μ D.baseValue b.B₁

variable {D}

lemma Valid.recorded (h : D.Valid μ) (hm : b.s.bound ≤ b.B₁) (i : T.Labels) :
    Bdd μ (D.fields.d i) b.B₁ := by
  rcases i with _|⟨i,y⟩
  · exact h.low.bound
  · intro x hx
    exact (((h.records i).bounded x hx).eval y.property).trans (by simpa using hm)

lemma Valid.bdd (h : D.Valid μ) (hm : b.s.bound ≤ b.B₁)
    {t : Role T.Labels C.H} (ht : t.valid) :
    Bdd μ (D.fields.eval t) b.B₁ := by
  cases t with
  | F => exact h.actual
  | G => exact h.baseValue
  | old i => exact h.recorded hm i
  | fixed y =>
    intro x hx
    exact ((h.chart.bounded x hx).eval (show vnorm y ≤ 1 from ht)).trans (by simpa using hm)

lemma Valid.unit (h : D.Valid μ) (q : b.Checks G R τ δ κ ε)
    {t : Role T.Labels C.H} (ht : t.valid) : Bdd μ (D.normalized t) 1 := by
  have hb := zero_lt_one.trans_le q.B1
  have hh := (h.bdd q.B1' ht).smul b.B₁⁻¹
  rw [abs_of_pos (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne'] at hh
  exact hh

lemma Valid.half (h : D.Valid μ) : Bdd μ (fun x => (1/2:ℝ) • D.w x) 1 := by
  have hh := h.fit.smul (1/2)
  norm_num at hh
  exact hh

end Scenario
end LogRank.ScaleModel
