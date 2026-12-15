module
public import LogRank.ScaleInput.Bounds

/-! The input pencil for the residual comparison at a specified left position. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel.Scenario.Prepared
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleAffine
open scoped Classical Matrix Kronecker


variable {X Z I J : Type} [Fintype X] [Fintype Z]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}


theorem input (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
    (hm : Fintype.card I + Fintype.card J ≤ b.m)
    {f : I → Role T.Labels C.H} (hf : ∀ i, (f i).valid)
    {A : Matrix (J → Z) (I → Z) ℝ} (ha : Small A) (i : I) :
    ∃ (U : Type) (_ : Fintype U) (a : X → U → ℝ) (L : Matrix (J → Z) (U × C.H) ℝ)
      (n d : ℕ), (Fintype.card U:ℝ) ≤ b.s.K^b.s.D ∧ Op L (b.largeBase G ^ 2) ∧
      Bdd μ a 1 ∧ (∀ x, 0 < μ x → Op (slice L (a x)) b.inputCap) ∧
      Readable μ D.pack (b.largeBase G) n d a ∧ n ≤ b.length ∧ d ≤ b.m*(b.p+2) ∧
      ∀ x, 0 < μ x → ∀ y, slice L (a x) *ᵥ y =
        A *ᵥ ScaleTransfer.product (fun k => D.fields.eval (Function.update f i (.fixed y) k) x) := by
  have hi : Fintype.card I ≤ b.m := by omega
  obtain ⟨hn,hd⟩ := low_orders hm i
  exact ⟨_,_,lowVector D f i,selected i A C.A (b.B₁^Fintype.card (Rest i)),_,_,
    h.low_dim q hi i,h.pencil_raw q hi ha i,h.low_unit q hf i,
    h.pencil_cap q hi hf ha i,h.low_readable q hf i,hn,hd,
    fun x _ y => pencil_apply D A f (zero_lt_one.trans_le q.B1) i x y⟩

#print axioms input

end LogRank.ScaleModel.Scenario.Prepared
