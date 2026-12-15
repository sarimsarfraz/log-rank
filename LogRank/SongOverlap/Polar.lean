module
public import LogRank.SongZhang.OverlapSpec

/-!
# Cross terms of a positive square root

A polar factor of the rectangular cross term witnesses the trace inequality
directly. The two complementary pieces may have different sizes. No trace
norm or perturbation argument is required.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram.Ridge
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι]

omit [DecidableEq ι] in
lemma trace_young (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) {H : Mat ι} (h : Small H)
    {a : ℝ} (ha : 0 < a) :
    (A * B * H).trace ≤ a * hs2 A + hs2 B / (4*a) := by
  have hc := hs2_cs Aᵀ (B * H)
  rw [transpose_transpose,hs2_transpose,← Matrix.mul_assoc] at hc
  have he := hc.trans (mul_le_mul_of_nonneg_left (h.hs_right B) (hs2_nn _))
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4*a)]
  by_contra! h₀
  have hA := hs2_nn A
  rcases hA.eq_or_lt with hA|hA
  · rw [← hA,zero_mul] at he
    have ht : (A * B * H).trace = 0 := by nlinarith
    rw [ht,← hA] at h₀
    linarith [hs2_nn B]
  · have h₁ := mul_lt_mul_of_pos_left h₀ hA
    nlinarith only [h₁,he,sq_nonneg ((A*B*H).trace - 2*a*hs2 A)]

/-- A rectangular polar decomposition, in the direction needed below. -/
lemma polar (C : Matrix ι κ ℝ) :
    ∃ (D : Mat ι) (H : Matrix ι κ ℝ), D.PosSemidef ∧ Small H ∧
      C = D * H ∧ C * Hᵀ = D ∧ D * D = C * Cᵀ := by
  let D := root (cogram_psd C)
  have hs : Dᵀ = D := root_symm _
  have hd : D * D = C * Cᵀ := root_mul _
  have hg : D * Dᵀ = C * Cᵀ := by rwa [hs]
  have h : Dom (C*Cᵀ) (D*Dᵀ) := by rw [hg]; exact Dom.refl _
  obtain ⟨hf,hc⟩ := factor h
  refine ⟨D,back D * C,root_psd _,hc,hf.symm,?_,hd⟩
  rw [transpose_mul,← Matrix.mul_assoc,← hg,Matrix.mul_assoc,← transpose_mul,
    back_symm,← Matrix.mul_assoc,back_right]

private lemma polar_trace (A : Mat ι) (B : Mat κ) (C H : Matrix ι κ ℝ) (D : Mat ι)
    (hD : D.PosSemidef) (hc : C = D * H) (hd : C * Hᵀ = D)
    (he : D*D = C*Cᵀ) (hp : (A + H * B * Hᵀ - (D+D)).PosSemidef) :
    2 * hs2 C ≤ ((A*C + C*B)*Hᵀ).trace := by
  have h := (Dom.of_psd hp).pair hD
  rw [add_mul,trace_add,add_mul,trace_add] at h
  rw [Matrix.add_mul,trace_add,Matrix.mul_assoc,hd,hs2_trace,← he]
  have hx : (H*B*Hᵀ*D).trace = (C*B*Hᵀ).trace := by
    rw [trace_mul_cycle,← Matrix.mul_assoc,← hc]
  rw [hx] at h
  linarith

/-- If the two blocks together form an isometry, their cross term on S
has a witness in the trace dual of the corresponding cross term on S². -/
lemma polar_cross {S : Mat τ} (hS : S.PosSemidef) (U : Matrix ι τ ℝ) (V : Matrix κ τ ℝ)
    [DecidableEq τ] (h : Uᵀ * U + Vᵀ * V = 1) :
    ∃ H : Matrix κ ι ℝ, Small H ∧
      2 * hs2 (U*S*Vᵀ) ≤ (U*(S*S)*Vᵀ*H).trace := by
  let C := U*S*Vᵀ
  let A := U*S*Uᵀ
  let B := V*S*Vᵀ
  obtain ⟨D,H,hD,hH,hc,hd,he⟩ := polar C
  have hct : H*Cᵀ = D := by rw [← transpose_transpose H,← transpose_mul,hd,symm_of_psd hD]
  have hp : (A + H*B*Hᵀ - (D+D)).PosSemidef := by
    have h₁ := psd_compress hS (Uᵀ - Vᵀ*Hᵀ)
    rw [transpose_sub,transpose_mul,transpose_transpose,transpose_transpose,transpose_transpose,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul] at h₁
    have h₂ : H * V * S * Uᵀ = D := by
      rw [← hct]
      simp only [C,transpose_mul,transpose_transpose,symm_of_psd hS,Matrix.mul_assoc]
    have h₃ : U * S * (Vᵀ * Hᵀ) = D := by rw [← Matrix.mul_assoc]; exact hd
    have h₄ : H * V * S * (Vᵀ * Hᵀ) = H*B*Hᵀ := by simp only [B,Matrix.mul_assoc]
    rw [h₂,h₃,h₄] at h₁
    convert h₁ using 1
    unfold A
    abel
  have ht : U*(S*S)*Vᵀ = A*C + C*B := by
    calc
      _ = U*S*(Uᵀ*U + Vᵀ*V)*S*Vᵀ := by simp only [h,Matrix.mul_one,Matrix.mul_assoc]
      _ = _ := by simp only [A,C,B,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  refine ⟨Hᵀ,hH.transpose,?_⟩
  rw [ht]
  exact polar_trace A B C H D hD hc hd he hp

private def both (A B : Mat ι) : Matrix (ι ⊕ ι) ι ℝ := Matrix.of (Sum.elim A B)

omit [DecidableEq ι] in
private lemma both_gram (A B : Mat ι) : (both A B)ᵀ * both A B = Aᵀ * A + Bᵀ * B := by
  ext i j
  simp only [Matrix.mul_apply,transpose_apply,Fintype.sum_sum_type,both,of_apply,
    Matrix.add_apply]; rfl

omit [DecidableEq ι] in
private lemma both_dual (A B : Mat ι) {H : Matrix (ι ⊕ ι) ι ℝ} (h : Small H) :
    ∃ L R : Mat ι, Small L ∧ Small R ∧ (both A B)ᵀ * H = Aᵀ * L + Bᵀ * R := by
  let L := Matrix.of fun i : ι => H (Sum.inl i)
  let R := Matrix.of fun i : ι => H (Sum.inr i)
  have hp (v : ι → ℝ) :
      (L *ᵥ v) ⬝ᵥ (L *ᵥ v) + (R *ᵥ v) ⬝ᵥ (R *ᵥ v) ≤ v ⬝ᵥ v := by
    have he := h v
    rw [dotProduct,Fintype.sum_sum_type] at he
    exact he
  refine ⟨L,R,fun v => ?_,fun v => ?_,?_⟩
  · exact (le_add_of_nonneg_right (dot_nn _)).trans (hp v)
  · exact (le_add_of_nonneg_left (dot_nn _)).trans (hp v)
  · ext i j
    simp only [Matrix.mul_apply,transpose_apply,Fintype.sum_sum_type,both,L,R,of_apply,
      Matrix.add_apply]; rfl

omit [DecidableEq ι] in
private lemma trace_cyclic (A B C : Mat ι) :
    (A * B * C * Aᵀ).trace = (Aᵀ*A*(B*C)).trace := by
  rw [trace_mul_cycle]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
private lemma trace_square (S : Mat ι) (hs : Sᵀ = S) (A : Mat ι) :
    hs2 (A * S) = (Aᵀ*A*(S*S)).trace ∧ hs2 (S * Aᵀ) = (Aᵀ*A*(S*S)).trace := by
  have h : hs2 (A*S) = _ := calc
    _ = (A*S*S*Aᵀ).trace := by rw [hs2_trace,transpose_mul,hs,← Matrix.mul_assoc]
    _ = (Aᵀ*A*(S*S)).trace := trace_cyclic _ _ _
  exact ⟨h,by rw [← hs2_transpose,transpose_mul,hs,transpose_transpose,h]⟩

omit [DecidableEq ι] in
private lemma sandwich {S P Q Z : Mat ι} (hs : Sᵀ = S) (hp : P.PosSemidef)
    (hz : Z.PosSemidef) (h₁ : Dom Z P) (h₂ : Dom Z Q) :
    (Z*S*Z*S).trace ≤ (P*S*Q*S).trace := by
  have hZ := psd_compress hz S
  have hP := psd_compress hp S
  rw [hs] at hZ hP
  have ha := h₁.pair hZ
  have hb := h₂.pair hP
  simp only [← Matrix.mul_assoc] at ha hb
  rw [Matrix.mul_assoc (Z*S),trace_mul_comm (Z*S) (P*S)] at hb
  simp only [← Matrix.mul_assoc] at hb
  refine ha.trans (hb.trans_eq ?_)
  rw [Matrix.mul_assoc (Q*S),trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Trace overlap for two positive effects. The more easily factored
square UᵀU can have a smaller trace than P. -/
lemma overlap_effects {P Q S U W : Mat ι} (hS : S.PosSemidef)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (hz : Dom (Uᵀ*U) P) (hpq : Dom P Q)
    (hw : Wᵀ * W = 1-Q) {r : ℝ}
    (hr : 3*r/4 ≤ (Uᵀ*U*(S*S)).trace) (hc : (Q*(S*S)).trace ≤ 2*r)
    (hf : ∀ H : Mat ι, Small H → (U*(S*S)*Wᵀ*H).trace ≤ 3*r/8) :
    r/16 ≤ (P*S*Q*S).trace := by
  let Z := Uᵀ * U
  have hZ := gram_psd U
  have hqz : (Q-Z).PosSemidef := (hz.trans hpq).psd (symm_of_psd hZ) (symm_of_psd hq)
  let R := root hqz
  have hR : Rᵀ * R = Q-Z := root_gram hqz
  let V := both W R
  have hv : Vᵀ*V = 1-Z := by rw [both_gram,hw,hR]; abel
  have hi : Uᵀ * U + Vᵀ * V = 1 := by rw [hv]; unfold Z; abel
  have hs := symm_of_psd hS
  obtain ⟨H,hH,h₁⟩ := polar_cross hS U V hi
  obtain ⟨L,J,hL,hJ,h₂⟩ := both_dual W R hH
  rw [Matrix.mul_assoc _ Vᵀ,h₂,Matrix.mul_add,trace_add,← Matrix.mul_assoc,
    ← Matrix.mul_assoc (U*(S*S)) Rᵀ] at h₁
  have h₃ := trace_young (U*S) (S*Rᵀ) hJ (a := 1/2) (by norm_num)
  rw [← Matrix.mul_assoc (U*S),Matrix.mul_assoc U S S,
    (trace_square _ hs U).1,(trace_square _ hs R).2,hR,sub_mul,trace_sub] at h₃
  have h₄ : hs2 (U*S*Vᵀ) = (Z*(S*S)).trace - (Z*S*Z*S).trace := by
    rw [hs2_trace,transpose_mul,transpose_mul,transpose_transpose,hs,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Vᵀ,hv,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.sub_mul,trace_sub,trace_cyclic,Matrix.mul_assoc (U*S) Z S,
      trace_cyclic]
    simp only [Z,Matrix.mul_assoc]
  rw [h₄] at h₁
  have h₅ := sandwich hs hp hZ hz (hz.trans hpq)
  change 3*r/4 ≤ (Z*(S*S)).trace at hr
  unfold Z at hr h₁ h₃
  linarith only [hr,hc,hf L hL,h₁,h₃,h₅]

end LogRank.SongZhang.Gram.Ridge
