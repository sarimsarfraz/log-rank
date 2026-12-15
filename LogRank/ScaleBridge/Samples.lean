module
public import LogRank.ScaleBalance.Rectangle
public import LogRank.ScaleModel.Spec

/-! Scaling the matched fields and pairing their tensor squares. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge
open ScaleBalance ScaleNuclear ScaleTransfer ScaleAlgebra Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}
  {α C δ γ : ℝ} {n : ℕ} {Θ : Mat V}

def half (s : X → V → ℝ) : X → V → ℝ := fun x => (1/2:ℝ) • s x

def doubled (s : X → V → ℝ) : X → V × V → ℝ :=
  fun x => prodVec (half s x) (half s x)

lemma unit (h : Matched p s Θ b) (x) (hx : 0 < p x) : vnorm (half s x) ≤ 1 := by
  rw [half,vnorm_scale,abs_of_pos (by norm_num)]
  linarith only [h.bound x hx]

lemma doubled_mass (h : Matched p s Θ b) (hρ : ρ.AC p) :
    hs2 (sample ρ (doubled s)) ≤ 1 := by
  rw [sample_sq]
  refine ρ.E_le_of_forall_le fun x hx => ?_
  rw [doubled,vnorm_prod]
  exact pow_le_one₀ (mul_self_nonneg _) ((mul_le_of_le_one_right (vnorm_nn _)
    (unit h x (hρ x hx))).trans (unit h x (hρ x hx)))

omit [Fintype V] in
lemma second_half (p : Law X) (s : X → V → ℝ) :
    second p (half s) = (1/4:ℝ) • second p s := by
  ext i j
  simp only [second,Matrix.sum_apply,Matrix.smul_apply,projector,vecMulVec_apply,half,
    Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma close_half (h : Matched p s Θ b) (hρ : Change p ρ b)
    {A : Matrix W V ℝ} (ha : nuclear (second ρ (half s) - Aᵀ * A) ≤ δ) :
    nuclear ((1/4:ℝ) • Θ - Aᵀ * A) ≤ 2 / b + δ := by
  have he : (1/4:ℝ) • Θ - Aᵀ * A =
      (1/4:ℝ) • (Θ - second ρ s) + (second ρ (half s) - Aᵀ * A) := by
    rw [second_half,smul_sub]
    abel
  rw [he]
  apply (ScaleNuclear.triangle _ _).trans
  refine add_le_add ?_ ha
  rw [ScaleNuclear.scale,ScaleNuclear.sub_comm Θ,abs_of_pos (by norm_num)]
  exact (mul_le_mul_of_nonneg_left (h.close ρ hρ)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by ring)

lemma doubled_dot (h : Represents M p q L s t) (hm : ∀ x y, (M x y)^2 = 1)
    (hl : 1 ≤ L) (x y) (hx : 0 < p x) (hy : 0 < q y) :
    doubled s x ⬝ᵥ doubled t y = 1 / (16*L^2) := by
  have e := hm x y
  rw [h x y hx hy,mul_pow] at e
  have h₀ : 0 < L := by linarith
  simp only [doubled,prod_dot,half,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  field_simp
  nlinarith only [e]

def ones (X : Type) : X → Unit → ℝ := fun _ _ => 1

lemma ones_mass (p : Law X) : fnorm (sample p (ones X)) = 1 := by
  rw [fnorm,sample_sq]
  simp [ones,vnorm_sq,dotProduct]

/-- The sign-square identity collapses the cross-pairing to a rank-one matrix,
including rows and columns that have zero probability. -/
theorem doubled_bound (h : Represents M p q L s t) (hm : ∀ x y, (M x y)^2 = 1)
    (hl : 1 ≤ L) :
    nuclear (sample p (doubled s) * (sample q (doubled t))ᵀ) ≤ 1 / (16*L^2) := by
  have he : sample p (doubled s) * (sample q (doubled t))ᵀ =
      (1 / (16*L^2)) • (sample p (ones X) * (sample q (ones Y))ᵀ) := by
    ext x y
    rw [sample_pair,Matrix.smul_apply,smul_eq_mul,sample_pair]
    rcases (p.nn x).eq_or_lt with hx|hx
    · simp [← hx]
    rcases (q.nn y).eq_or_lt with hy|hy
    · simp [← hy]
    rw [doubled_dot h hm hl x y hx hy]
    simp [ones,dotProduct]
    ring
  rw [he,ScaleNuclear.scale,abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ((schatten _ _).trans ?_)
  rw [ones_mass,ones_mass,one_mul]

end LogRank.ScaleBridge
