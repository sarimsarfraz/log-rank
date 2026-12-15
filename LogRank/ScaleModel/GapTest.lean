module
public import LogRank.ScaleModel.GapEstimate

/-! The distinguished input can be tested against the full list of paired outputs. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine ScaleTransfer ScaleCuts
variable {X Z U I J : Type} [Fintype X] [Fintype Z] [Fintype U]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

theorem gap_test (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε) (ho : D.Untested μ)
    (hm : Fintype.card I + Fintype.card J ≤ b.m)
    (f : I → Role T.Labels C.H) (g : J → Role T.Labels C.H)
    (hf : ∀ i, (f i).valid) (hg : ∀ j, (g j).valid)
    (A : Matrix (J → Z) (I → Z) ℝ) (ha : Small A) (i : I) :
    ∃ K : X → Matrix (J → Z) C.H ℝ,
      (∀ x, 0 < μ x → Op (K x) b.inputCap) ∧
      (∀ x, 0 < μ x → ∀ y, K x *ᵥ y =
        A *ᵥ product (fun k => D.fields.eval (Function.update f i (.fixed y) k) x)) ∧
      |jointGap μ K D.r (D.twin ∘ g)| ≤ (1+2*b.B₀)^b.m*(2*τ) := by
  obtain ⟨z,hz⟩ := h.light q ho
  obtain ⟨V,fv,a,L,n,d,hd,hL,ha,hc,hr,hn,hd',he⟩ := h.input q hm hf ha i
  have hi : D.Pencil μ G a L := ⟨hd,hL,ha,hc,n,d,hr,hn,hd'⟩
  exact ⟨_,hc,he,h.gap_twin q hi (by omega) hz hg⟩

#print axioms gap_test
end LogRank.ScaleModel
