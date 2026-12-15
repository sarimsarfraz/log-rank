module
public import LogRank.ScaleBalance.Stable

/-! Pairwise sign agreement from a common stable second moment. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer Entropy.Law
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

variable {Θ : Mat V} {u v : V → ℝ}

lemma outer_norm (u : V → ℝ) (v : W → ℝ) :
    fnorm (vecMulVec u v) = vnorm u * vnorm v := by
  rw [fnorm,vnorm,vnorm,← sqrt_mul (dot_nn _),dot_sq,dot_sq]
  simp only [hs2,vecMulVec_apply,mul_pow,← mul_sum,← sum_mul]

lemma outer_ip (p : Law X) (s : X → V → ℝ) (u v : V → ℝ) :
    ip (second p s) (vecMulVec u v) = p.E fun x => (s x ⬝ᵥ u) * (s x ⬝ᵥ v) := by
  rw [second,ip,transpose_sum,Finset.sum_mul,trace_sum,Law.E]
  refine sum_congr rfl fun x _ => ?_
  change ip _ _ = _
  simp only [ip_sum,projector,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,dotProduct,
    sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Matched.test (h : Matched p s Θ b) (hr : Change p ρ b)
    (hu : vnorm u ≤ 2) (hv : vnorm v ≤ 2) :
    |ρ.E (fun x => (s x ⬝ᵥ u) * (s x ⬝ᵥ v)) - ip Θ (vecMulVec u v)| ≤ 32/b := by
  rw [← outer_ip,← ip_sub]
  apply (ip_bound _ _).trans
  rw [outer_norm]
  have he : fnorm (second ρ s - Θ) ≤ nuclear (second ρ s - Θ) :=
    sqrt_le_iff.mpr ⟨ScaleNuclear.nonneg _,(frob_bound _).1⟩
  calc
    _ ≤ 8/b * (2*2) := mul_le_mul (he.trans (h.close ρ hr))
      (mul_le_mul hu hv (vnorm_nn _) (by norm_num))
      (mul_nonneg (vnorm_nn _) (vnorm_nn _))
      ((ScaleNuclear.nonneg _).trans (h.close ρ hr))
    _ = _ := by ring

/-- If the sign of a test is exactly constant on an event of sufficient mass,
it determines the sign of the reference test. -/
lemma Matched.forced (h : Matched p s Θ b) (hb : 0 < b)
    (hl : 64 * L^2 ≤ b) (hu : vnorm u ≤ 2) (hv : vnorm v ≤ 2)
    {A : X → Prop} {c : ℝ} (ha : exp (-b) ≤ p.prob A)
    (hc : ∀ x, 0 < p x → A x → L^2 * ((s x ⬝ᵥ u) * (s x ⬝ᵥ v)) = c) :
    |c - L^2 * ip Θ (vecMulVec u v)| ≤ 1/2 := by
  have hpos := (exp_pos _).trans_le ha
  have hr : Change p (p.condition A) b := (change_condition A hpos).mono (by
    have hh := log_le_log (exp_pos _) ha
    rw [log_exp] at hh
    linarith)
  have he : L^2 * (p.condition A).E (fun x => (s x ⬝ᵥ u) * (s x ⬝ᵥ v)) = c := by
    rw [← E_mul_left]
    exact ((p.condition A).E_congr fun x hx => by
      obtain ⟨hx',ha'⟩ := (p.condition_pos_iff A hpos x).mp hx
      exact hc x hx' ha').trans ((p.condition A).E_const c)
  have hg := mul_le_mul_of_nonneg_left (h.test hr hu hv) (sq_nonneg L)
  rw [← he,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact hg.trans (by field_simp; linarith)

/-- Uniformly predicting a column relative to one fixed reference column
uses no preferred eigenvector of the reference covariance. -/
theorem predict (h : Matched p s Θ b) (hb : 0 < b) (hl : 64 * L^2 ≤ b)
    (hm : ∀ x y, (M x y)^2 = 1) (hr : Represents M p q L s t)
    (ht : ∀ y, 0 < q y → vnorm (t y) ≤ 2)
    (z y : Y) (hz : 0 < q z) (hy : 0 < q y) :
    ∃ c : ℝ, p.prob (fun x => M x z * M x y ≠ c) ≤ exp (-b) := by
  let f := fun x => M x z * M x y
  have he (x) : f x = 1 ∨ f x = -1 :=
    sq_eq_one_iff.mp (by unfold f; rw [mul_pow,hm,hm,mul_one])
  have ht' (x) (hx : 0 < p x) :
      L^2 * ((s x ⬝ᵥ t z) * (s x ⬝ᵥ t y)) = f x := by
    dsimp only [f]
    rw [hr x z hx hz,hr x y hx hy]
    ring
  by_contra! hbad
  have h₁ := h.forced hb hl (ht z hz) (ht y hy) (hbad (-1)).le
    (c := 1) (fun x hx ha => (ht' x hx).trans ((he x).resolve_right ha))
  have h₂ := h.forced hb hl (ht z hz) (ht y hy) (hbad 1).le
    (c := -1) (fun x hx ha => (ht' x hx).trans ((he x).resolve_left ha))
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

end LogRank.ScaleBalance
