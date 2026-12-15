module

public import LogRank.ScaleModel.ScenarioComparison
public import LogRank.ScaleTerminal.Scaled

/-!
# Support and size estimates for one step of the polynomial model
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function

variable {b : Step} {w : Work}

lemma scale_ge (b : Step) : b.start.B ≤ b.B₀ := by
  have hm : 1 ≤ b.M := b.s.bound_ge
  exact (le_mul_of_one_le_left (zero_le_one.trans b.start.hB) hm).trans
    (le_add_of_nonneg_right zero_le_one)

lemma scale_pos (b : Step) : 0 < b.B₀ :=
  zero_lt_one.trans_le (b.start.hB.trans (scale_ge b))

lemma margin (b : Step) : b.start.B+3+b.M*b.B₀ ≤ b.B₁ := by
  have hm : 1 ≤ b.M := b.s.bound_ge
  have ht := (scale_pos b).le
  unfold Step.B₁
  linarith only [hm,scale_ge b,ht,mul_nonneg (zero_le_one.trans hm) ht]

lemma output_ge (b : Step) : b.start.B+2 ≤ b.B₁ := by
  have hm : 1 ≤ b.M := b.s.bound_ge
  linarith only [margin b,mul_nonneg (zero_le_one.trans hm) (scale_pos b).le]

lemma output_one (b : Step) : 1 ≤ b.B₁ := by
  linarith only [output_ge b,b.start.hB]

lemma factor_le (b : Step) : b.s.bound ≤ b.B₁ := by
  have hm : 1 ≤ b.M := b.s.bound_ge
  change b.M ≤ _
  linarith only [margin b,b.start.hB,le_mul_of_one_le_right (zero_le_one.trans hm)
    (b.start.hB.trans (scale_ge b))]

lemma loss_ge (b : Step) : 1 ≤ wordLoss b.m b.B₁ := by
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp))
    (by linarith only [output_one b])

lemma low_dim (h : NumericStep replacementCheck b w) : b.d ≤ w.d₁ :=
  (le_add_of_nonneg_right h.d₀).trans ((le_add_of_nonneg_right zero_le_one).trans h.dim₁)

lemma high_dim (h : NumericStep replacementCheck b w) : 1 ≤ w.e₁ := by
  obtain ⟨_,_,_,_,_,_,q⟩ := h.comparison
  exact q.he

lemma input_dim (h : NumericStep replacementCheck b w) : b.e ≤ b.z := by
  obtain ⟨_,_,_,_,_,_,q⟩ := h.comparison
  have hc : b.e * b.t⁻¹ ≤ b.s.T^2 := q.dimension
  have ht : 0 < b.t := zero_lt_one.trans_le (q.hl.trans q.ht)
  rw [← div_eq_mul_inv,div_le_iff₀ ht,Step.t,← pow_add] at hc
  have hn := b.hn
  have hk := b.hk'
  exact hc.trans (pow_le_pow_right₀ b.s.ht (by omega))

variable {X Z : Type} [Fintype X] [Fintype Z] {μ ν : Law X}
  {C : Chart X Z b.p} {c : ℝ}

lemma chart_shift (h : C.Valid μ b.d b.start.P b.start.S b.M) (hs : Shift μ ν c) :
    C.Valid ν b.d b.start.P b.start.S b.M :=
  ⟨h.dim,h.unit.shift hs,fun x hx => h.caps x (hs.support hx),
    fun x hx => h.bounded x (hs.support hx)⟩

lemma chart_widen (h : NumericStep replacementCheck b w)
    (hc : C.Valid μ b.d b.start.P b.start.S b.M) :
    C.Valid μ w.d₁ w.P₁ w.S₁ b.s.bound :=
  ⟨hc.dim.trans (low_dim h),hc.unit,fun x hx =>
    (hc.caps x hx).mono h.P₁ (zero_le_one.trans b.start.hS) h.S₁,hc.bounded⟩

lemma compose {d e P S : ℝ} {v : X → C.H → ℝ}
    (hc : C.Valid μ b.d b.start.P b.start.S b.M)
    (hv : Expressed μ b.q v d e P S) (hs : b.start.S ≤ S) :
    Expressed μ (b.p+b.q) (fun x => C.map x *ᵥ v x) (b.d+d) e
      (b.midCap P) (b.start.P*S*2) := by
  have hS := zero_le_one.trans (b.start.hS.trans hs)
  have hp := zero_le_one.trans b.start.hP
  exact (hv.compose hc.unit (fun x hx =>
    (hc.caps x hx).mono le_rfl (zero_le_one.trans b.start.hS) hs)
    hc.bounded b.start.hP hS b.s.bound_ge).mono
      (add_le_add_left hc.dim d) le_rfl le_rfl (by positivity) le_rfl

end LogRank.ScaleAdvance
