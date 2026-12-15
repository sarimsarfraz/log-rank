module
public import LogRank.ScaleTerminal.Pool

/-! A single regularization for the low fields and the unprojected words. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {X Z Q : Type} [Fintype X] [Fintype Z] [Fintype Q] {μ : Law X}
  {b : Pass} {ζ ε : ℝ} {B : Pool X} {E : Q → Entry B Z}

lemma refresh_words (h : b.Tail ζ ε) (hb : B.Valid μ b) (he : ∀ q, (E q).Valid b)
    (hq : Fintype.card Q ≤ b.n+2) :
    ∃ ν, Shift μ ν (b.s.K^(b.rankRate+b.gap)) ∧ B.Regular ν b ∧
      ∀ q, (E q).Regular ν b := by
  let U : B.L ⊕ Q → Type := Sum.elim B.U (fun q => (E q).Space)
  let fi : ∀ i, Fintype (U i) := by
    rintro (i | q)
    · exact B.fu i
    · change Fintype (E q).Space
      infer_instance
  let u : ∀ i, X → U i → ℝ := fun i => match i with
    | .inl j => B.u j
    | .inr q => (E q).word
  have hu : ∀ i, Bdd μ (u i) 1 := by
    rintro (i | q)
    · exact hb.unit i
    · exact Entry.unit_word hb (E q)
  have hd : ∀ i, (Fintype.card (U i):ℝ) ≤ b.s.K^b.s.D := by
    rintro (i | q)
    · exact (hb.dim i).trans (Numeric.low_dim h)
    · exact Entry.dim h hb (he q)
  have hi : (Fintype.card (B.L ⊕ Q):ℝ) ≤ 10*(b.n+2:ℝ) := by
    rw [Fintype.card_sum]
    have := hb.count
    exact_mod_cast (by omega : Fintype.card B.L + Fintype.card Q ≤ 10*(b.n+2))
  obtain ⟨ν,hν,hp⟩ := refresh (V := U) (u := u) b.s.reg h.grow hi hd hu
  refine ⟨ν,hν,⟨fun i => hp.scalar (.inl i),fun i j => hp.mixed (.inl i) (.inl j),
    fun i => hp.linear (.inl i)⟩,fun q => hp.scalar (.inr q)⟩

namespace Pool

def Heavy (B : Pool X) (μ : Law X) (b : Pass) (ζ : ℝ) (x : X) :=
  ∀ i, vnorm (B.part μ b i none x - mean μ (B.part μ b i none)) ≤ ζ

lemma heavy_prob (h : b.Tail ζ ε) (hb : B.Valid μ b) (hr : B.Regular μ b) :
    μ.prob (fun x => ¬B.Heavy μ b ζ x) ≤ 1/4 := by
  let test : B.L → X → Prop := fun i x =>
    ζ < vnorm (B.part μ b i none x - mean μ (B.part μ b i none))
  have hk := b.s.hk0
  have hz := h.hζ
  have ht := Numeric.tpos b
  have hi (i : B.L) (_ : i ∈ (univ : Finset B.L)) :
      μ.prob (test i) ≤ b.s.T^9*(4*b.s.K^(-b.rankRate/3))/ζ^2 :=
    Spectral.heavy_prob (B.spectrum μ i) (Numeric.mid_min b) (hb.unit i) ht (by positivity)
      (linear_variance b.s.hk h.rate h.lower (hb.unit i) (hr.linear i)) hz
  have hm : (Fintype.card B.L:ℝ) ≤ 10*(b.n+2:ℝ) := by
    have := hb.count
    exact_mod_cast (by omega : Fintype.card B.L ≤ 10*(b.n+2))
  refine (Stretched.prob_mono_on μ (Q := fun x => ∃ i ∈ univ, test i x) ?_).trans
    ((Stretched.prob_union_le μ univ test hi).trans (le_trans ?_ h.first))
  · intro x _ hx
    unfold Heavy at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,mem_univ _,hi⟩
  · rw [card_univ]
    exact mul_le_mul_of_nonneg_right hm (by positivity)

end Pool
end LogRank.ScaleTerminal
