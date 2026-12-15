module
public import LogRank.TangentArity.Response

/-! Concentration of the entire input Gram in normalized Frobenius norm. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X I V Z : Type} [Fintype X] [Fintype I] [Fintype V] [Fintype Z]
  {μ ν : Law X} {a : Signal μ V} {R k δ : ℝ} {p : ℕ}
  {B : Matrix Z (I × V) ℝ}

def gram (B : Matrix Z (I × V) ℝ) (v : V → ℝ) := (response B v)ᵀ * response B v
def baseline (a : Signal μ V) (B : Matrix Z (I × V) ℝ) :=
  ∑ x, μ x • gram B (a.v x)

omit [Fintype I] in
lemma baseline_psd (a : Signal μ V) (B : Matrix Z (I × V) ℝ) :
    (baseline a B).PosSemidef :=
  posSemidef_sum _ fun x _ => (gram_psd _).smul (μ.nn x)

lemma baseline_trace (a : Signal μ V) (B : Matrix Z (I × V) ℝ) :
    (baseline a B).trace = μ.E (fun x => hs2 (response B (a.v x))) := by
  simp only [baseline,gram,trace_sum,trace_smul,smul_eq_mul,Law.E,hs2_tr]

lemma deviation (a : Signal μ V) (B : Matrix Z (I × V) ℝ) (x : X) :
    let f := fun x => ScaleSigns.block (blocks (Bᵀ*B)) (a.v x) (a.v x)
    hs2 (gram B (a.v x) - baseline a B) = vnorm (f x - mean μ f)^2 := by
  simp only [hs2,Matrix.sub_apply,baseline,gram,gram_entry_response,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,vnorm_sq,dot_sq,Fintype.sum_prod_type,Pi.sub_apply,
    mean,Finset.sum_apply,Pi.smul_apply]

structure GramParams (V : Type) [Fintype V] (k R δ : ℝ) (p : ℕ) : Prop where
  base : 2 ≤ k
  large : 384 ≤ log k
  scale : 0 < R
  order : 1 ≤ p
  dimension : (Fintype.card V:ℝ)+Fintype.card V ≤ 4^p
  error : 128*p*(R^2)^2*k^(-(1/6:ℝ)) < δ^4

theorem gram_error (g : GramParams V k R δ p)
    (hs : Scalar μ k 1 a.v) (h : Op B R) (hd : 0 < (Fintype.card I:ℝ)) :
    μ.prob (fun x => (Fintype.card I:ℝ)*δ^4 < hs2 (gram B (a.v x) - baseline a B)) ≤
      exp (-(k^(1/2:ℝ))) := by
  by_contra! hu
  obtain ⟨ν,hν,he⟩ := Shift.on_set hu.le
  have ht : Op (Bᵀ*B) (R^2) := by rw [sq]; exact h.transpose.comp h
  have hc : 0 < (Fintype.card I:ℝ)*(R^2)^2 := by
    have hr := g.scale
    positivity
  have hv := changed_variance g.base g.large hs hν.change hc (blocks_square ht)
    (tr_blocks_square ht) g.order g.dimension
  have hm := ν.le_E_of_forall_le (fun x hx => (he x hx).le)
  simp_rw [deviation] at hm
  have hl := hm.trans hv
  exact (not_lt_of_ge hl) (by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left g.error hd)
    ring)

end LogRank.TangentArity.Cut
