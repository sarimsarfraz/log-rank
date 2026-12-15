module
public import LogRank.CubePower.Signals

/-! A positive contraction tested against two states. The proof uses a spectral measurement. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}


lemma scalar_effect {p q h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < p → 0 < q)
    (hh : 0 ≤ h) (hu : h ≤ 1) :
    h * p ≤ 2 * (h * q) + 2 * (p * (log p - log q) - p + q) := by
  rcases hp.eq_or_lt with h0|hp'
  · rw [← h0]
    nlinarith
  have hq' := ha hp'
  have ht : 0 < 1+h := by positivity
  have h₁ : h/2 ≤ log (1+h) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos ht)
    field_simp
    nlinarith
  have h₂ := log_le_sub_one_of_pos (show 0 < q*(1+h)/p by positivity)
  rw [log_div (by positivity) hp'.ne',log_mul hq'.ne' ht.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hp
  rw [mul_sub,mul_sub,mul_one,mul_div_cancel₀ _ hp'.ne'] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hp]

lemma classical_effect {p q : Law X} (ha : p.AC q) (f : X → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    (∑ x, f x * p x) ≤ 2 * (∑ x, f x * q x) + 2 * p.KL q := by
  have hs := Finset.sum_le_sum (s := univ) (fun x _ =>
    scalar_effect (p.nn x) (q.nn x) (ha x) (hn x) (hu x))
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,p.total,q.total,sub_add_cancel]
    at hs
  exact hs

def basisTest (e : Frame ι) : Measurement ι ι where
  F i := e.op (fun j => if j = i then 1 else 0)
  symm i := e.op_symm _
  idem i := by
    rw [e.op_mul]
    exact congrArg _ (funext fun j => by split <;> norm_num)
  orth i j h := by
    rw [e.op_mul,← e.op_zero]
    apply congrArg
    funext k
    by_cases hk : k = i
    · simp [hk,h]
    simp [hk]
  total := by
    rw [← e.op_one]
    simp only [Frame.op,← Matrix.sum_mul,← Matrix.mul_sum]
    exact congrArg (fun F => e.U * F * e.Uᵀ) (by
      ext i j; simp [Matrix.sum_apply,diagonal_apply])

lemma measure_basis (e : Frame ι) (ρ : State ι) (i : ι) :
    (basisTest e).law ρ i = quad ρ.A (e.U.col i) := by
  change (e.op (fun j => if j = i then 1 else 0) * ρ.A).trace = _
  rw [trace_mul_comm,e.trace_op]
  simp

theorem effect_bound {ρ σ : State ι} (ha : ρ.AC σ) {F : Mat ι} (h : Contractive F) :
    (F * ρ.A).trace ≤ 2 * (F * σ.A).trace + 2 * ρ.rel σ := by
  let e := frame h.1.isHermitian
  let f := h.1.isHermitian.eigenvalues
  have hf : e.op f = F := spectral _
  have hu (i : ι) : f i ≤ 1 := by
    rw [← e.op_basis f i,hf]
    exact (h.le _).trans_eq (e.col_unit i)
  have hm := classical_effect ((basisTest e).law_ac ha) f (spectral_nn h.1) hu
  simp only [measure_basis,← e.trace_op,hf] at hm
  rw [trace_mul_comm,trace_mul_comm F σ.A]
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((basisTest e).dpi ha) (by norm_num)))

end LogRank.CubePower
