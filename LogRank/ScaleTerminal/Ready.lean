module
public import LogRank.ScaleTerminal.Source

/-! The homogeneous representation and the tape satisfy the common terminal bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


namespace Source
variable {X Z : Type} [Fintype X] [Fintype Z] {μ : Law X} {b : Pass} {ζ ε : ℝ}

structure Ready {p : ℕ} (S : Source X Z p) (T : Tape X Z p) (μ : Law X)
    (f : X → Z → ℝ) (b : Pass) : Prop where
  pool : (S.pool T).Valid μ b
  entries : ∀ q, (S.entries T q).Valid b
  count : Fintype.card (Option T.D) ≤ b.n+2
  active : ∀ x, 0 < μ x → f x = (S.active T).apply (S.point T) x

lemma prepare (h : b.Tail ζ ε)
    (T : Tape X Z b.p) (f : X → Z → ℝ) (hd : Fintype.card T.D ≤ b.n)
    (hh : ∀ i, (Fintype.card (T.entry i).H:ℝ) ≤ b.z)
    (he : ∀ i, (T.entry i).Valid μ b.low b.depth.P b.depth.S b.s.bound)
    (hf : Expressed μ b.p f b.low b.low b.depth.P b.depth.S) :
    ∃ S : Source X Z b.p, S.Ready T μ f b := by
  obtain ⟨U,H,fu,fh,A,u,v,hU,hH,hu,hv,hA⟩ := hf
  let S : Source X Z b.p := ⟨⟨U,H,fu,fh,A,u⟩,v⟩
  obtain ⟨x,hx⟩ := μ.exists_pos
  refine ⟨S,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · change Fintype.card (Option (Option T.D)) ≤ b.n+2
    rw [Fintype.card_option,Fintype.card_option]
    omega
  · rintro (_|(_|i))
    · exact hH
    · exact hU
    · exact (he i).dim
  · rintro (_|(_|i))
    · exact hv
    · exact hu
    · exact (he i).unit
  · rintro (_|i)
    · refine ⟨?_,?_,?_⟩
      · change Fintype.card (Option (Fin b.p)) ≤ b.p+1
        rw [Fintype.card_option,Fintype.card_fin]
      · change (Fintype.card Unit:ℝ) ≤ b.s.K^b.s.D
        simpa using (Numeric.low b).trans (Numeric.low_dim h)
      · exact (hA x hx).1.raw.on_right (Op.push (S.reorder T).injective)
    · refine ⟨?_,(hh i).trans h.output,((he i).caps x hx).raw⟩
      change Fintype.card (Fin b.p) ≤ b.p+1
      rw [Fintype.card_fin]
      omega
  · rw [Fintype.card_option]
    omega
  · intro y hy
    rw [active_apply]
    exact (hA y hy).2

end Source
end LogRank.ScaleTerminal
