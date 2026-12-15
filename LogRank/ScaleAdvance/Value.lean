module

public import LogRank.ScaleAdvance.First

/-!
# Value bounds before and after extracting the dictionary fit
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function

variable {b : Step} {w : Work} {X Z : Type} [Fintype X] [Fintype Z]
  {μ : Law X} {C : Chart X Z b.p} {f Y : X → Z → ℝ} {v y : X → C.H → ℝ}

lemma piece {a : ReplaceData}
    (he : Expressed μ a.p f a.d a.e a.P a.S) (hb : Bdd μ f a.B₁) :
    ∃ D : Piece X Z a.p, D.Valid μ a ∧ D.f = f := by
  obtain ⟨U,H,_,_,A,u,z,hU,hH,hu,hz,ha⟩ := he
  exact ⟨⟨⟨U,H,_,_,A,u⟩,z,f⟩,⟨hU,hH,hu,hz,
    fun x hx => (ha x hx).1,fun x hx => (ha x hx).2,hb⟩,rfl⟩

lemma Prepared.full (s : Prepared b w μ C f Y v) (h : NumericStep replacementCheck b w) :
    Bdd μ (fun x => Y x + b.B₀ • C.map x *ᵥ v x) (b.start.B+2) := by
  simpa only [sub_sub_cancel] using
    (s.source.sub s.error).mono (show b.start.B+2*w.τ ≤ b.start.B+2 by linarith only [h.hτ'])

lemma contribution (hc : C.Valid μ b.d b.start.P b.start.S b.M) (hy : Bdd μ y 1) :
    Bdd μ (fun x => b.B₀ • C.map x *ᵥ y x) (b.M*b.B₀) := by
  intro x hx
  rw [vnorm_scale,abs_of_pos (scale_pos b),mul_comm b.M]
  refine mul_le_mul_of_nonneg_left ?_ (scale_pos b).le
  simpa only [mul_one] using (hc.bounded x hx).eval (hy x hx)

lemma Prepared.bound (s : Prepared b w μ C f Y v) (h : NumericStep replacementCheck b w) :
    Bdd μ Y b.B₁ := by
  have hs := ((s.full h).sub (contribution s.chart s.unit)).mono
    (show b.start.B+2+b.M*b.B₀ ≤ b.B₁ by linarith only [margin b])
  intro x hx
  simpa only [Pi.sub_apply,add_sub_cancel_right] using hs x hx

lemma Prepared.base (s : Prepared b w μ C f Y v) (h : NumericStep replacementCheck b w)
    (hy : Bdd μ (v-y) 1) :
    Bdd μ (fun x => Y x + b.B₀ • C.map x *ᵥ y x) (b.start.B+2+b.M*b.B₀) := by
  intro x hx
  have hs := ((s.full h).sub (contribution s.chart hy)) x hx
  simpa only [Pi.sub_apply,Matrix.mulVec_sub,smul_sub,add_sub_assoc,sub_sub_cancel]
    using hs

lemma retained (h : NumericStep replacementCheck b w)
    (he : Expressed μ b.p f b.d 1 b.start.P b.start.S) (hb : Bdd μ f 1) :
    ∃ D : Piece X Z b.p, D.Valid μ (b.replacement w) ∧ D.f = f :=
  piece (a := b.replacement w) (he.mono (low_dim h) (high_dim h)
    h.P₁ (zero_le_one.trans b.start.hS) h.S₁) (hb.mono (output_one b))

end LogRank.ScaleAdvance
