module
public import LogRank.TangentArity.MatrixStrip

/-! Interpolating a repeated channel with a final projection fixing the signal. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  {μ : Law X} {ν : Law Y}

def powerC (n : ℕ) (B : Matrix I I ℂ) : Matrix (Fin n → I) (Fin n → I) ℂ :=
  Matrix.of fun i j => ∏ t, B (i t) (j t)

lemma powerC_pw (n : ℕ) (B : Matrix I I ℂ) (v : I → ℂ) :
    powerC n B *ᵥ pw n v = pw n (B *ᵥ v) := by
  funext i
  simp only [powerC,pw,mulVec,dotProduct,Matrix.of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum fun t j => B (i t) j * v j).symm

omit [Fintype I] in
lemma OnStrip.power {B : ℂ → Matrix I I ℂ} (h : OnStrip B) (n : ℕ) :
    OnStrip (fun z => powerC n (B z)) :=
  fun i j => Strip.prod _ (fun t => h (i t) (j t)) univ

def repeatC {n : ℕ} (D : Mat (Fin n → I)) (B : Matrix I I ℂ) :=
  D.map Complex.ofReal * powerC n B

lemma repeat_action {n : ℕ} (D : Mat (Fin n → I)) (B : Matrix I I ℂ) (a : Signal μ I)
    (x : X) :
    repeatC D B *ᵥ lift ((a.copies n).v x) = opC D (pw n (B *ᵥ lift (a.v x))) := by
  change _ *ᵥ lift (powR n (a.v x)) = _
  rw [repeatC,← mulVec_mulVec,lift_pow,powerC_pw]
  rfl

lemma repeat_fixed {n : ℕ} (D : Mat (Fin n → I)) (B : Matrix I I ℂ) (a : Signal μ I)
    (x : X) (hx : Dᵀ *ᵥ (a.copies n).v x = (a.copies n).v x) :
    (repeatC D B)ᵀ *ᵥ lift ((a.copies n).v x) = pw n (Bᵀ *ᵥ lift (a.v x)) := by
  rw [repeatC,transpose_mul,← mulVec_mulVec]
  change powerC n Bᵀ *ᵥ opC Dᵀ (lift ((a.copies n).v x)) = _
  rw [opC_lift,hx]
  change _ *ᵥ lift (powR n (a.v x)) = _
  rw [lift_pow,powerC_pw]

variable [DecidableEq I]

omit [DecidableEq I] in
lemma repeat_derivative {n : ℕ} (D : Mat (Fin n → I)) (a : Signal μ I)
    (B : ℂ → Matrix I I ℂ) (h₀ : ∀ x, 0 < μ x → (B 0)ᵀ *ᵥ lift (a.v x) = lift (a.v x))
    (hf : ∀ x, 0 < μ x → Dᵀ *ᵥ (a.copies n).v x = (a.copies n).v x)
    (d : X → ℝ)
    (hd : ∀ x, 0 < μ x →
      HasDerivAt (fun z => lift (a.v x) ⬝ᵥ (B z *ᵥ lift (a.v x))) (d x:ℂ) 0) :
    HasDerivAt (fun z => meanC μ (fun x => lift ((a.copies n).v x) ⬝ᵥ
      (repeatC D (B z) *ᵥ lift ((a.copies n).v x)))) ((n * μ.E d:ℝ):ℂ) 0 := by
  rw [← Law.E_mul_left,← meanC_lift]
  refine derivative_meanC μ (fun x z => lift ((a.copies n).v x) ⬝ᵥ
    (repeatC D (B z) *ᵥ lift ((a.copies n).v x))) _ ?_
  intro x hx
  have hh (z : ℂ) : lift ((a.copies n).v x) ⬝ᵥ (repeatC D (B z) *ᵥ lift ((a.copies n).v x)) =
      (lift (a.v x) ⬝ᵥ B z *ᵥ lift (a.v x))^n := by
    rw [← dotProduct_transpose_mulVec,repeat_fixed _ _ _ _ (hf x hx)]
    change lift (powR n (a.v x)) ⬝ᵥ _ = _
    rw [lift_pow,dot_pw,dotProduct_transpose_mulVec]
  simp_rw [hh]
  have hf₀ : lift (a.v x) ⬝ᵥ (B 0 *ᵥ lift (a.v x)) = 1 := by
    rw [← dotProduct_transpose_mulVec,h₀ x hx,dot_lift,a.unit x hx,Complex.ofReal_one]
  have h := (hd x hx).pow n
  simp only [hf₀,one_pow,mul_one] at h
  rw [Complex.ofReal_mul,Complex.ofReal_natCast]
  exact h

theorem tensor_strip {n : ℕ} (D : Mat (Fin n → I)) (a : Signal μ I) (b : Signal ν I)
    (hac : (a.copies n).ensemble.state.AC (b.copies n).ensemble.state)
    (hf : ∀ x, 0 < μ x → Dᵀ *ᵥ (a.copies n).v x = (a.copies n).v x)
    {B : ℂ → Matrix I I ℂ} (hB : OnStrip B)
    (h₀ : ∀ x, 0 < μ x → (B 0)ᵀ *ᵥ lift (a.v x) = lift (a.v x))
    (d : X → ℝ)
    (hd : ∀ x, 0 < μ x →
      HasDerivAt (fun z => lift (a.v x) ⬝ᵥ (B z *ᵥ lift (a.v x))) (d x:ℂ) 0)
    {c : ℝ}
    (hl : ∀ z : ℂ, z.re = 0 → ∀ x, 0 < μ x → cnorm ((B z)ᵀ *ᵥ lift (a.v x)) ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1 →
      ν.E (fun y => cnorm (opC D (pw n (B z *ᵥ lift (b.v y))))^2) ≤ exp (2*c)) :
    2*(n * μ.E d) ≤ (a.copies n).ensemble.state.rel (b.copies n).ensemble.state + 2*c := by
  have he : OnStrip (fun z => repeatC D (B z)) :=
    (OnStrip.const _).mul (hB.power n)
  conv_lhs => rhs; rw [← Complex.ofReal_re (n * μ.E d)]
  refine matrix_strip _ _ hac he ?_ (repeat_derivative D a B h₀ hf d hd) ?_ ?_
  · intro x hx
    rw [repeat_fixed _ _ _ _ (hf x hx),h₀ x hx,← lift_pow]
    rfl
  · intro z hz x hx
    rw [repeat_fixed _ _ _ _ (hf x hx),cnorm_pw]
    exact pow_le_one₀ (cnorm_nn _) (hl z hz x hx)
  · intro z hz
    simp_rw [repeat_action]
    exact hr z hz

end LogRank.TangentArity

