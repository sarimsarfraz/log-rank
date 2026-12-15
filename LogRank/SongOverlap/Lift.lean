module
public import LogRank.SongOverlap.Effect

/-! The overlap estimate for two consecutive regularization levels. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram.Ridge
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι β : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  [Fintype β] {r s : ℝ}

private lemma dual_cost (p : Law X) (g : Mat X) {U W : X → Mat ι}
    (L R : X → Matrix ι β ℝ) (hs : 0 < s)
    (hL : s * p.E (fun i => hs2 (L i)) ≤ 4*r)
    (hR : p.E (fun i => hs2 (R i)) ≤ s*r/32)
    (h : ∀ i x, g i x • (U i * (W x)ᵀ) = L i * (R x)ᵀ) :
    ∀ H : Mat (X × ι), Small H →
      (blocks U * tensor ι (mask (fun i => √(p i)) g) * (blocks W)ᵀ * H).trace ≤ 3*r/8 := by
  intro H hH
  rw [tower_mul p L R U W g h]
  refine (trace_young _ _ hH (a := s/16) (by positivity)).trans ?_
  rw [hs2_transpose,tower_hs,tower_hs]
  have h₁ : p.E (fun i => hs2 (R i)) / (4*(s/16)) ≤ r/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

private lemma coupled_overlap (p : Law X) (ρ : State X) (hd : ∀ x, ρ.A x x = p x)
    {P Q U W : X → Mat ι} (hp : ∀ i, (P i).PosSemidef) (hq : ∀ i, (Q i).PosSemidef)
    (hz : ∀ i, Dom ((U i)ᵀ * U i) (P i)) (hpq : ∀ i, Dom (P i) (Q i))
    (hw : ∀ i, (W i)ᵀ * W i = 1-Q i)
    (hr : 3*r/4 ≤ p.E (fun i => ((U i)ᵀ * U i).trace))
    (hc : p.E (fun i => (Q i).trace) ≤ 2*r)
    (hf : ∀ H : Mat (X × ι), Small H →
      (blocks U * tensor ι ρ.A * (blocks W)ᵀ * H).trace ≤ 3*r/8) :
    r/16 ≤ p.E (fun x => ((couple p ρ hd).post x).E (fun i => (P i * Q x).trace)) := by
  rw [← couple_trace]
  refine overlap_effects (tensor_psd (root_psd ρ.psd)) (blocks_psd hp) (blocks_psd hq)
    (U := blocks U) (W := blocks W) ?_ (blocks_dom hp hq hpq) ?_ ?_ ?_ ?_
  · rw [blocks_transpose,blocks_mul]
    exact blocks_dom (fun _ => gram_psd _) hp hz
  · simp only [blocks_transpose,blocks_mul,hw,← blocks_sub,blocks_one]
  · simp only [tensor_mul,root_mul,blocks_transpose,blocks_mul,diag_trace,hd]
    exact hr
  · simp only [tensor_mul,root_mul,diag_trace,hd]
    exact hc
  · rw [tensor_mul,root_mul]
    exact hf

/-- Given a smooth change of scale and a transport factorization, the
square root coupling has a substantial expected trace product. -/
theorem two_levels (p : Law X) (z : X → ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (B C : X → Matrix X ι ℝ) (A : X → Matrix X β ℝ) (V : X → Matrix β X ℝ)
    (ha : ∀ i, Small (A i)) (hv : ∀ x, Small (V x))
    (ht : ∀ i x, gauss z c i x • B i = A i * V x * C x)
    (hm : ∀ i, Dom ((B i)ᵀ * B i) ((C i)ᵀ * C i)) (hs : 0 < s)
    (hr : p.E (fun i => (eff (s/64) ((C i)ᵀ * C i)).trace) ≤
      2 * p.E (fun i => (eff s ((B i)ᵀ * B i)).trace)) :
    p.E (fun i => (eff s ((B i)ᵀ * B i)).trace) / 16 ≤
      p.E (fun x => ((gaussian p z hc).post x).E (fun i =>
        (eff s ((B i)ᵀ * B i) * eff (s/64) ((C x)ᵀ * C x)).trace)) := by
  let P i := eff s ((B i)ᵀ * B i)
  let Q i := eff (s/64) ((C i)ᵀ * C i)
  let r := p.E (fun i => (P i).trace)
  let U i := eff (s/2) ((B i)ᵀ * B i)
  have ht' : 0 < s/64 := by positivity
  have hP (i) : (P i).PosSemidef := eff_psd hs (gram_psd _)
  have hQ (i) : (Q i).PosSemidef := eff_psd ht' (gram_psd _)
  have hW (i) : (1-Q i).PosSemidef :=
    (eff_small ht' (gram_psd (C i))).psd (symm_of_psd (hQ i)) transpose_one
  let W i := root (hW i)
  have hw (i) : (W i)ᵀ * W i = 1-Q i := root_gram _
  have hpq (i) : Dom (P i) (Q i) := (eff_mono hs (gram_psd _) (gram_psd _) (hm i)).trans
    (eff_scale ht' (by linarith) (gram_psd _))
  have hlow : 3*r/4 ≤ p.E (fun i => ((U i)ᵀ * U i).trace) := by
    have h := p.E_mono fun i _ => half_trace hs (gram_psd _) (gram_psd _) (hm i)
    simp only [Law.E_add,Law.E_mul_left] at h
    unfold r P U
    linarith only [h,hr]
  refine coupled_overlap p (kernel p z hc) (kernel_diag p z hc) hP hQ
    (fun i => half_small hs (gram_psd _)) hpq hw hlow hr ?_
  let L i := fitter (B i) s * A i
  let R x := (V x * (C x * (W x)ᵀ))ᵀ
  refine dual_cost p (gauss z c) (U := U) (W := W) L R hs ?_ ?_ ?_
  · rw [← Law.E_mul_left]
    change _ ≤ 4 * p.E (fun i => (P i).trace)
    rw [← Law.E_mul_left]
    exact p.E_mono fun i _ => (mul_le_mul_of_nonneg_left ((ha i).hs_right _) hs.le).trans
      (fitter_cost (B i) hs)
  · have h (x) : hs2 (R x) ≤ (s/64) * (Q x).trace := by
      unfold R
      rw [hs2_transpose]
      exact ((hv x).hs_left _).trans_eq (residual_cost (C x) ht' (hw x))
    have h' := p.E_mono (fun x _ => h x)
    rw [Law.E_mul_left] at h'
    change _ ≤ s * r / 32
    change p.E (fun i => (Q i).trace) ≤ 2 * r at hr
    nlinarith only [h',mul_le_mul_of_nonneg_left hr hs.le]
  · intro i x
    unfold U L R
    rw [← fitter_mul,transpose_transpose,← Matrix.smul_mul,← Matrix.mul_smul,ht]
    simp only [Matrix.mul_assoc]

end LogRank.SongZhang.Gram.Ridge
