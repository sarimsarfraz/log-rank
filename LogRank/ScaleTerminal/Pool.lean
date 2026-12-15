module
public import LogRank.ScaleTerminal.Discard
public import LogRank.ScaleModel.Tape

/-! A common pool of low fields and tensor maps depending on their words. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


/-- Distinct low fields are kept once, even when a word repeats its label. -/
structure Pool (X : Type) where
  L : Type
  fl : Fintype L
  U : L → Type
  fu : ∀ i, Fintype (U i)
  u : ∀ i, X → U i → ℝ

attribute [instance] Pool.fl Pool.fu

/-- The active word has a one-dimensional last argument. For a recorded
map the last argument is arbitrary and the error bound will be uniform in it. -/
structure Entry {X : Type} (B : Pool X) (Z : Type) where
  I : Type
  fi : Fintype I
  di : DecidableEq I
  H : Type
  fh : Fintype H
  label : I → B.L
  A : Matrix Z ((∀ i, B.U (label i)) × H) ℝ

attribute [instance] Entry.fi Entry.di Entry.fh

variable {X Z : Type} [Fintype X] [Fintype Z] {μ ν : Law X} {b : Pass}
  {B : Pool X} {F : Collection X} {c : ℝ}

namespace Pool

structure Valid (B : Pool X) (μ : Law X) (b : Pass) : Prop where
  count : Fintype.card B.L ≤ b.n+2
  dim : ∀ i, (Fintype.card (B.U i):ℝ) ≤ b.low
  unit : ∀ i, Bdd μ (B.u i) 1

lemma Valid.shift (h : B.Valid μ b) (hc : Shift μ ν c) : B.Valid ν b :=
  ⟨h.count,h.dim,fun i => (h.unit i).shift hc⟩

def Regular (B : Pool X) (μ : Law X) (b : Pass) :=
  Paired μ b.s.K b.rankRate B.u

def spectrum (B : Pool X) (μ : Law X) (i : B.L) := Spectrum.make μ (B.u i)

def part (B : Pool X) (μ : Law X) (b : Pass) (i : B.L) (t : Bin b.mid) :=
  Spectral.part (B.spectrum μ i) b.s.T t

lemma unit_part (h : B.Valid μ b) (i : B.L) (t : Bin b.mid) :
    Bdd μ (B.part μ b i t) 1 :=
  Spectral.bdd _ (h.unit i) _ _

lemma scalar_part (h : B.Regular μ b) (i : B.L) (t : Bin b.mid) :
    Scalar μ b.s.K b.rankRate (B.part μ b i t) :=
  Spectral.scalar _ (h.scalar i) _ _

lemma spread_part (h : B.Valid μ b) (i : B.L) (t : Bin b.mid) :
    Spread μ (B.part μ b i t) (b.s.T^Bin.index t)⁻¹ :=
  Spectral.spread _ (h.unit i) (Numeric.tpos b) t

end Pool

namespace Entry
variable (E : Entry B Z)

abbrev Space := ∀ i, B.U (E.label i)
abbrev Choice (b : Pass) := E.I → Bin b.mid

def word (x : X) : E.Space → ℝ := product (fun i => B.u (E.label i) x)
def chunk (μ : Law X) (b : Pass) (t : E.Choice b) (x : X) : E.Space → ℝ :=
  product (fun i => B.part μ b (E.label i) (t i) x)

def apply (v : E.H → ℝ) (x : X) := E.A *ᵥ prodVec (E.word x) v

structure Valid (b : Pass) : Prop where
  slots : Fintype.card E.I ≤ b.p+1
  last : (Fintype.card E.H:ℝ) ≤ b.s.K^b.s.D
  op : Op E.A b.raw

def Regular (μ : Law X) (b : Pass) := Scalar μ b.s.K b.rankRate E.word

variable {E}

lemma dim {ζ ε : ℝ} (h : b.Tail ζ ε) (hb : B.Valid μ b) (he : E.Valid b) :
    (Fintype.card E.Space:ℝ) ≤ b.s.K^b.s.D :=
  Numeric.product_dim (U := fun i => B.U (E.label i)) h (fun i => hb.dim (E.label i)) he.slots

omit [Fintype Z] in
lemma unit_word (hb : B.Valid μ b) (E : Entry B Z) : Bdd μ E.word 1 :=
  fun x hx => product_unit (fun i => hb.unit (E.label i) x hx)

omit [Fintype Z] in
lemma scalar_chunk (h : E.Regular μ b) (t : E.Choice b) :
    Scalar μ b.s.K b.rankRate (E.chunk μ b t) := by
  let A (i : E.I) := (B.spectrum μ (E.label i)).proj
    (Spectral.region (B.spectrum μ (E.label i)) b.s.T (t i))
  have ha : Op (tensorMap A) 1 := by
    simpa only [prod_const_one] using Op.product (A := A) (a := fun _ => 1)
      (fun i => (B.spectrum μ (E.label i)).proj_op _)
  have hh := ha.scalar h
  simp only [word,tensorMap_apply] at hh
  exact hh

omit [Fintype Z] in
lemma sum_chunk (E : Entry B Z) (μ : Law X) (b : Pass) (x : X) :
    ∑ t : E.Choice b, E.chunk μ b t x = E.word x := by
  let p : ∀ i, Bin b.mid → B.U (E.label i) → ℝ :=
    fun i t => B.part μ b (E.label i) t x
  have hp (i : E.I) : (∑ t, p i t) = B.u (E.label i) x :=
    Spectral.sum _ _ _ _
  exact (product_sum p).symm.trans (congrArg product (funext hp))

end Entry
end LogRank.ScaleTerminal
