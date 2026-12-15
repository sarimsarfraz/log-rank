module
public import LogRank.ScaleTerminal.Exceptional

/-! The next collection contains the original low components and one field per
nonconstant spectral bin for each distinct low input. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {X : Type} [Fintype X] {μ ν : Law X} {F : Collection X} {B : Pool X}
  {b : Pass} {ζ ε c : ℝ}

abbrev Retained (F : Collection X) (b : Pass) := {i : F.L // F.level i ≤ b.mid}
abbrev Added (B : Pool X) (b : Pass) := B.L × Fin (b.mid-9)

def Pool.region (B : Pool X) (μ : Law X) (b : Pass) (z : Added B b) :=
  Spectral.region (B.spectrum μ z.1) b.s.T (some z.2 : Bin b.mid)

def smaller (F : Collection X) (B : Pool X) (μ : Law X) (b : Pass) : Collection X where
  L := Retained F b ⊕ Added B b
  fl := inferInstance
  U := Sum.elim (fun i => F.U i.val) (fun z => ↥(B.region μ b z))
  fu := by
    rintro (i|z)
    · exact F.fu i.val
    · change Fintype ↥(B.region μ b z)
      infer_instance
  level := Sum.elim (fun i => F.level i.val) (fun z => z.2.val+10)
  u := by
    rintro (i|z)
    · exact F.u i.val
    · exact fun x => ((B.spectrum μ z.1).basis (B.region μ b z))ᵀ *ᵥ B.u z.1 x

lemma smaller_count (h : b.Tail ζ ε) (hf : F.Valid μ b.s.T b.n b.W)
    (hb : B.Valid μ b) : (Fintype.card (smaller F B μ b).L:ℝ) ≤ b.W' := by
  change (Fintype.card (Retained F b ⊕ Added B b):ℝ) ≤ b.W'
  rw [Fintype.card_sum, Nat.cast_add]
  refine le_trans (add_le_add ((Nat.cast_le.mpr (Fintype.card_le_of_injective
    (Subtype.val : Retained F b → F.L) Subtype.val_injective)).trans hf.count) ?_) h.fields
  have hh : Fintype.card (Added B b) ≤ 10*(b.n+2)^2 := by
    rw [Fintype.card_prod,Fintype.card_fin,sq]
    have hn := Numeric.mid_max b
    exact (Nat.mul_le_mul hb.count (by omega : b.mid-9 ≤ b.n+2)).trans (by omega)
  exact_mod_cast hh

lemma smaller_valid (h : b.Tail ζ ε) (hf : F.Valid μ b.s.T b.n b.W)
    (hb : B.Valid μ b) (hν : Shift μ ν c) :
    (smaller F B μ b).Valid ν b.s.T b.mid b.W' := by
  have hw : b.W ≤ b.W' := le_trans (le_add_of_nonneg_right (by positivity)) h.fields
  have hT := Numeric.tpos b
  refine ⟨smaller_count h hf hb,?_,?_,?_,?_⟩
  · rintro (i|z)
    · exact hf.lower i.val
    · change 9 ≤ z.2.val+10
      omega
  · rintro (i|z)
    · exact i.property
    · change z.2.val+10 ≤ b.mid
      omega
  · rintro (i|z)
    · exact (hf.dim i.val).trans (mul_le_mul_of_nonneg_right hw (by positivity))
    · exact (Spectral.size (B.spectrum μ z.1) (hb.unit z.1) hT b.depth.hW
        (hb.dim z.1) z.2).trans (mul_le_mul_of_nonneg_right h.width (by positivity))
  · rintro (i|z)
    · exact (hf.unit i.val).shift hν
    · intro x hx
      exact (vnorm_small ((B.spectrum μ z.1).basis_op (B.region μ b z)).transpose.small
        (B.u z.1 x)).trans (hb.unit _ _ (hν.support hx))

end LogRank.ScaleTerminal
