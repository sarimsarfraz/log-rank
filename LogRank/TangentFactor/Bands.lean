module
public import LogRank.TangentFactor.Split

/-!
# High and low parts in the projected coordinates
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {X U V W Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  {T : Matrix (V × W) U ℝ} {δ ω : ℝ} {μ : Law X}

structure Bands (μ : Law X) (z : X → Z → ℝ) (ω : ℝ) where
  I : Type
  [fin : Fintype I]
  A : Matrix Z I ℝ
  op : Op A 1
  size : ω * Fintype.card I ≤ 1
  low : Mat Z
  bound : Op low 1
  eq : low = 1-A*Aᵀ
  spread : Spread μ (fun x => low *ᵥ z x) ω

attribute [instance] Bands.fin

def divide {z : X → Z → ℝ} (h : Bdd μ z 1) (hw : 0 ≤ ω) : Bands μ z ω := by
  let H := High.make (second_psd μ z) hw
  apply Classical.choice
  obtain ⟨I,hI,A,hA,hQ,hsize⟩ := H.budget
  refine ⟨⟨I,A,hA,hsize.trans (by simpa only [one_pow] using h.trace_second),
    1-H.Q,H.comp_op,by rw [hQ],?_⟩⟩
  have he (M : Mat Z) : second μ (fun x => M *ᵥ z x) = M * second μ z * Mᵀ := by
    simp only [second,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      projector,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  rw [spread_iff,he,transpose_sub,transpose_one,H.symm]
  exact H.upper

namespace Thin
variable (q : Thin T δ) {b : X → V → ℝ}
    (c : Bands μ (fun x => q.Aᵀ *ᵥ b x) ω)

def image (q : Thin T δ) (b : X → V → ℝ) (x : X) := q.Aᵀ *ᵥ b x

lemma image_bound (hb : Bdd μ b 1) : Bdd μ (q.image b) 1 :=
  fun _ hx => (vnorm_small q.op.transpose.small _).trans (hb _ hx)

def low (x : X) := c.low *ᵥ (q.image b x)

def weak (x : X) := q.A *ᵥ (q.low c x)

def strong (x : X) := c.Aᵀ *ᵥ (q.image b x)

def embed := q.A * c.A

lemma embed_op : Op (q.embed c) 1 := q.op.on_right c.op

lemma low_bound (hb : Bdd μ b 1) : Bdd μ (q.low c) 1 :=
  fun _ hx => (vnorm_small c.bound.small _).trans (q.image_bound hb _ hx)

lemma weak_bound (hb : Bdd μ b 1) : Bdd μ (q.weak c) 1 :=
  fun _ hx => (vnorm_small q.op.small _).trans (q.low_bound c hb _ hx)

lemma strong_bound (hb : Bdd μ b 1) : Bdd μ (q.strong c) 1 :=
  fun _ hx => (vnorm_small c.op.transpose.small _).trans (q.image_bound hb _ hx)

def score (a : X → U → ℝ) (x : X) :=
  vnorm (test T (a x) (q.embed c *ᵥ q.strong c x))

lemma score_le (ht : Small T) {a : X → U → ℝ} (ha : Bdd μ a 1) (hb : Bdd μ b 1)
    (x : X) (hx : 0 < μ x) : q.score c a x ≤ 1 :=
  test_bdd ht (ha x hx)
    ((vnorm_small (q.embed_op c).small _).trans (q.strong_bound c hb _ hx))

lemma residual (x : X) :
    b x - q.weak c x = b x - q.A *ᵥ (q.image b x) + q.embed c *ᵥ q.strong c x := by
  rw [weak,low,c.eq,sub_mulVec,one_mulVec,mulVec_sub,embed,strong,
    ← mulVec_mulVec,← mulVec_mulVec]
  abel

lemma lost_score {a : X → U → ℝ} (ha : Bdd μ a 1) (hb : Bdd μ b 1)
    (x : X) (hx : 0 < μ x) :
    vnorm (test T (a x) (b x - q.weak c x)) ≤ δ + q.score c a x := by
  rw [q.residual c,test,mulVec_add]
  exact (vnorm_add _ _).trans (add_le_add (q.lost (ha x hx) (hb x hx)) le_rfl)

end Thin
end LogRank.TangentArity.Prune

