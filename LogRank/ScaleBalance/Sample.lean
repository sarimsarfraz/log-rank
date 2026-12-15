module
public import LogRank.ScaleNuclear.Singular
public import LogRank.ScaleNuclear.Procrustes
public import LogRank.ScaleNuclear.Root
public import LogRank.SongBridge.Coordinates
public import LogRank.SongZhang.Covariance

/-! Weighted signs and real sample matrices, allowing null labels. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open SongZhang.Bridge

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

def weighted (M : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) :=
  Matrix.of fun x y => √(p x) * M x y * √(q y)

def cost (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) : ℝ :=
  nuclear (weighted M p q)

omit [Fintype X] [Fintype Y] in
lemma weighted_flip (M : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) :
    weighted Mᵀ q p = (weighted M p q)ᵀ := by
  ext x y
  simp only [weighted,of_apply,transpose_apply]
  ring

lemma cost_flip (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) :
    cost Mᵀ q p = cost M p q := by rw [cost,cost,weighted_flip,transpose_eq]

lemma weighted_eq (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) :
    weighted M p q = weights p * M * weights q := by
  ext x y
  simp only [weighted,weights,of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma weighted_rank (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) :
    (weighted M p q).rank ≤ M.rank := by
  rw [weighted_eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem cost_bounds (hm : ∀ x y, (M x y)^2 = 1) (p : Law X) (q : Law Y) :
    1 ≤ cost M p q ∧ cost M p q ^ 2 ≤ M.rank := by
  have h := frob_bound (weighted M p q)
  have hh := (congrArg hs2 (weighted_eq M p q)).trans (weighted_mass p q M hm)
  rw [hh,mul_one] at h
  exact ⟨by unfold cost; nlinarith only [h.1,ScaleNuclear.nonneg (weighted M p q)],
    h.2.trans (Nat.cast_le.mpr (weighted_rank _ _ _))⟩

/-- Matrix of all labels scaled by the square roots of their probabilities. -/
def sample (p : Law X) (s : X → V → ℝ) : Matrix X V ℝ :=
  Matrix.of fun x i => √(p x) * s x i

omit [Fintype V] in
lemma sample_gram (p : Law X) (s : X → V → ℝ) :
    (sample p s)ᵀ * sample p s = second p s := by
  ext i j
  simp only [sample,of_apply,second,Matrix.sum_apply,Matrix.smul_apply,projector,
    vecMulVec_apply,smul_eq_mul,Matrix.mul_apply,transpose_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_mul_mul_comm (√(p x)) (s x i),mul_self_sqrt (p.nn x)]

lemma sample_sq (p : Law X) (s : X → V → ℝ) :
    hs2 (sample p s) = p.E (fun x => vnorm (s x)^2) := by
  simp only [hs2,sample,of_apply,mul_pow,sq_sqrt (p.nn _),← mul_sum,
    vnorm_sq,dot_sq,Law.E]

lemma sample_pair (p : Law X) (q : Law Y) (s : X → V → ℝ) (t : Y → V → ℝ) (x y) :
    (sample p s * (sample q t)ᵀ) x y =
      √(p x) * (s x ⬝ᵥ t y) * √(q y) := by
  simp only [Matrix.mul_apply,transpose_apply,sample,of_apply,dotProduct,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- A reconstruction identity is only required on the original positive supports. -/
def Represents (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) (L : ℝ)
    (s : X → V → ℝ) (t : Y → V → ℝ) : Prop :=
  ∀ x y, 0 < p x → 0 < q y → M x y = L * (s x ⬝ᵥ t y)

lemma Represents.flip (h : Represents M p q L s t) :
    Represents Mᵀ q p L t s := fun y x hy hx => by
  rw [transpose_apply,dotProduct_comm]
  exact h x y hx hy

lemma Represents.ac {ν : Law Y} (h : Represents M p q L s t)
    (hρ : ρ.AC p) (hν : ν.AC q) : Represents M ρ ν L s t :=
  fun x y hx hy => h x y (hρ x hx) (hν y hy)

lemma Represents.formula (h : Represents M p q L s t) (hl : 0 ≤ L) :
    cost M p q = L * nuclear (sample p s * (sample q t)ᵀ) := by
  have he : weighted M p q = L • (sample p s * (sample q t)ᵀ) := by
    ext x y
    rw [weighted,of_apply,Matrix.smul_apply,smul_eq_mul,sample_pair]
    rcases (p.nn x).eq_or_lt with hx|hx
    · simp [← hx]
    rcases (q.nn y).eq_or_lt with hy|hy
    · simp [← hy]
    rw [h x y hx hy]
    ring
  rw [cost,he,ScaleNuclear.scale,abs_of_nonneg hl]

end LogRank.ScaleBalance
