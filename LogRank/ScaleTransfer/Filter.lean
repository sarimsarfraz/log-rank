module

public import LogRank.ScaleTransfer.Binary

/-!
# A contraction adapted to a quadratic penalty

Writing A for the square root of the covariance S, and R for the positive
square root of AHA, take P = (R⁺ A)ᵀ. It obeys P R = A, controls H on its
range and decreases S in positive order. This construction works on singular
covariances without taking a limit.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U]
  [DecidableEq V] [DecidableEq U] {μ : Law X}

/-- In an eigenvector v of A with eigenvalue d, let w denote the image of
v by the contractive solution of RT = A. The inequality in this lemma
follows by pairing the positive form R on v - w with A. -/
lemma ordered_root_trace {A R : Mat V} (ha : A.PosSemidef) (hr : R.PosSemidef)
    (h : Dom (A * A) (R * R)) : (A*A).trace ≤ (A*R).trace := by
  let T := back R * A
  have h' : Dom (A * Aᵀ) (R * Rᵀ) := by simpa [symm_of_psd ha, symm_of_psd hr] using h
  obtain ⟨hT,ht⟩ := factor h'
  change R*T = A at hT
  have hT' : Tᵀ * R = A := by
    simpa [transpose_mul, symm_of_psd ha, symm_of_psd hr] using congrArg transpose hT
  have hpos := psd_pair ha (psd_compress hr (1-T))
  have he : (1-T)ᵀ * R * (1-T) = R - A - (A - A*T) := by
    rw [transpose_sub,transpose_one,Matrix.sub_mul,one_mul,hT',
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,hT]
  rw [he,Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, ← Matrix.mul_assoc A A T] at hpos
  have hu := (le_abs_self _).trans (psd_contract (cogram_psd A) ht)
  rw [symm_of_psd ha] at hu
  linarith only [hpos,hu]

lemma ordered_root_error {A R : Mat V} (ha : A.PosSemidef) (hr : R.PosSemidef)
    (h : Dom (A * A) (R * R)) :
    hs2 (R-A) ≤ (R*R).trace - (A*A).trace := by
  rw [hs2_tr, transpose_sub, symm_of_psd ha, symm_of_psd hr,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, trace_mul_comm R A]
  linarith only [ordered_root_trace ha hr h]

/-- The preconditioner realizes its outputs in the span of actual signals.
This will preserve both permutation symmetries and linear relations. -/
structure Prepared (s : Signal μ V) (H P : Mat V) : Prop where
  small : Small P
  cap : ∀ u, quad H (P *ᵥ u) ≤ u ⬝ᵥ u
  dom : Dom (P * s.ensemble.state.A * Pᵀ) s.ensemble.state.A
  overlap : 15/16 ≤ μ.E (fun x => quad P (s.v x))
  span : ∀ u, ∃ c : X → ℝ, (∀ x, μ x = 0 → c x = 0) ∧
    P *ᵥ u = ∑ x, c x • s.v x

omit [DecidableEq V] in
lemma ensemble_span (s : Signal μ V) (u : V → ℝ) :
    ∃ c : X → ℝ, (∀ x, μ x = 0 → c x = 0) ∧
      s.ensemble.state.A *ᵥ u = ∑ x, c x • s.v x := by
  refine ⟨fun x => μ x * (s.v x ⬝ᵥ u), fun x hx => by simp only [hx, zero_mul],?_⟩
  ext i
  simp only [Ensemble.state,Signal.ensemble,mulVec,dotProduct,Matrix.sum_apply,
    Matrix.smul_apply,projector,vecMulVec_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma gram_support {A S : Mat V} (h : S.PosSemidef) (he : A*Aᵀ = S) :
    S * pinv h * A = A := by
  subst S
  rw [Matrix.mul_assoc A Aᵀ, ← back]
  exact back_right _

lemma root_support {S : Mat V} (h : S.PosSemidef) :
    S * pinv h * root h = root h :=
  gram_support h (by rw [root_symm, root_mul])

lemma prepare (s : Signal μ V) {H : Mat V} (hH : H.PosSemidef) (hdom : Dom 1 H)
    (htrue : μ.E (fun x => quad H (s.v x)) ≤ 1 + 1/256) :
    ∃ P, Prepared s H P := by
  let S := s.ensemble.state.A
  let hS := s.ensemble.state.psd
  let A := root hS
  let hR := psd_compress hH A
  let R := root hR
  let P := (back R * A)ᵀ
  have hA : Aᵀ = A := root_symm _
  have hRs : Rᵀ = R := root_symm _
  have hAA : A*A = S := root_mul _
  have hRR : R*R = Aᵀ*H*A := root_mul _
  have h₁ : Dom (A*A) (R*R) := by
    rw [hRR]
    simpa only [hA, Matrix.mul_one] using hdom.compress A
  have h₂ : Dom (A*Aᵀ) (R*Rᵀ) := by rw [hA,hRs]; exact h₁
  obtain ⟨he,hp⟩ := factor h₂
  have hPR : P*R = A := by
    have hu := congrArg transpose he
    rw [transpose_mul,hRs,hA] at hu
    exact hu
  have hPT : Pᵀ = back R * A := transpose_transpose _
  have hP : Small P := hp.transpose
  refine ⟨P,hP,?_,?_,?_,?_⟩
  · intro u
    rw [← quad_compress]
    have hQ : Pᵀ * H * P = (back R * R) * (back R * R)ᵀ := by
      have hPP : P = A * (back R)ᵀ := by unfold P; rw [transpose_mul,hA]
      have hr : R*R = A*H*A := hRR.trans (by rw [hA])
      rw [hPT, hPP, transpose_mul (back R),hRs, ← Matrix.mul_assoc,
        Matrix.mul_assoc (back R) A H, Matrix.mul_assoc (back R) (A*H) A,
        ← hr]
      simp only [Matrix.mul_assoc]
    rw [hQ]
    have hu := (back_small R).transpose u
    rwa [← quad_gram,transpose_transpose] at hu
  · have hu := h₁.compress Pᵀ
    rw [transpose_transpose,hAA, ← Matrix.mul_assoc P R R,hPR] at hu
    have hv : R*Pᵀ = A := by rw [hPT,he]
    rw [Matrix.mul_assoc A R Pᵀ,hv,hAA] at hu
    exact hu
  · have hc := ordered_root_error (root_psd hS) (root_psd hR) h₁
    have htr : (A*A).trace = 1 := (congrArg Matrix.trace hAA).trans s.ensemble.state.tr
    have ht : (R*R).trace ≤ 1+1/256 := by
      rw [hRR,trace_mul_cycle,hA,hAA,trace_mul_comm]
      exact (s.ensemble.mean_test H).symm.le.trans htrue
    have he' : hs2 (P*(R-A)) ≤ 1/256 :=
      (hP.hs_left (R-A)).trans (hc.trans (by linarith only [htr,ht]))
    have hb := hs2_cs A (P*(R-A))
    have hsmall : hs2 A = 1 := by rw [hs2_tr,hA,htr]
    rw [hsmall,one_mul] at hb
    have hcc : (Aᵀ * (P*(R-A))).trace ≤ 1/16 := by
      exact le_of_sq_le_sq (by norm_num; exact hb.trans he') (by norm_num)
    rw [hA,Matrix.mul_sub P,hPR, Matrix.mul_sub, trace_sub,htr,trace_mul_comm,
      Matrix.mul_assoc,hAA] at hcc
    have hm : μ.E (fun x => quad P (s.v x)) = (P*S).trace := s.ensemble.mean_test P
    rw [hm]
    linarith
  · intro u
    have hh : S * pinv hS * P = P := by
      unfold P
      rw [transpose_mul,hA,← Matrix.mul_assoc]
      exact congrArg (fun M => M * (back R)ᵀ) (root_support hS)
    rw [← hh, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ensemble_span _ _

end LogRank.ScaleTransfer
