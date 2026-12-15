module
public import LogRank.ScaleBalance.Sample

/-! Normalized singular vectors and their common second moment. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open SongZhang.Bridge

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma null_rows (M : Matrix X Y ℝ) (p : Law X) (q : Law Y)
    (A : Matrix Y V ℝ) (x) (hx : p x = 0) (i) : (weighted M p q * A) x i = 0 := by
  simp [weighted,Matrix.mul_apply,hx]

/-- Divide out exactly the nonnull weights. -/
lemma field_exists (p : Law X) (U : Matrix X V ℝ) (hu : Uᵀ * U = 1)
    (hz : ∀ x, p x = 0 → ∀ i, U x i = 0) (d : V → ℝ) :
    ∃ s : X → V → ℝ, sample p s = U * diagonal d ∧
      second p s = diagonal (fun i => d i * d i) := by
  let s := fun x i => (U * diagonal d) x i / √(p x)
  have h : sample p s = U * diagonal d := by
    ext x i
    rw [sample,of_apply]
    rcases (p.nn x).eq_or_lt with hx|hx
    · rw [← hx,sqrt_zero,zero_mul,Matrix.mul_diagonal,hz x hx.symm,zero_mul]
    · exact mul_div_cancel₀ _ (sqrt_pos.mpr hx).ne'
  refine ⟨s,h,?_⟩
  rw [← sample_gram,h,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hu,
    Matrix.one_mul,diagonal_transpose,diagonal_mul_diagonal]

omit [DecidableEq V] in
lemma of_weighted (h : weighted M p q = L • (sample p s * (sample q t)ᵀ)) :
    Represents M p q L s t := by
  intro x y hx hy
  have g := congrArg (fun A : Matrix X Y ℝ => A x y) h
  dsimp only [weighted,of_apply,Matrix.smul_apply,smul_eq_mul] at g
  rw [sample_pair] at g
  apply mul_left_cancel₀ (sqrt_pos.mpr hx).ne'
  apply mul_right_cancel₀ (sqrt_pos.mpr hy).ne'
  rw [g]
  ring

omit [DecidableEq V] in
theorem factorization (hm : ∀ x y, (M x y)^2 = 1) (p : Law X) (q : Law Y) :
    ∃ (V : Type) (_ : Fintype V) (s : X → V → ℝ) (t : Y → V → ℝ),
      Fintype.card V ≤ M.rank ∧ Represents M p q (cost M p q) s t ∧
      second p s = second q t ∧ (second p s).trace = 1 := by
  obtain ⟨I,_,_,⟨e⟩⟩ := svd (weighted M p q)
  let L := cost M p q
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one (cost_bounds hm p q).1
  let d := fun i => √(e.σ i / L)
  have hd (i) : d i * d i = e.σ i / L := mul_self_sqrt (div_pos (e.pos i) hl).le
  have hx (x) (hx : p x = 0) (i) : e.U x i = 0 := by
    rw [← e.first,Matrix.mul_assoc]
    exact null_rows _ _ _ _ x hx i
  have hy (y) (hy : q y = 0) (i) : e.V y i = 0 := by
    rw [← e.second,Matrix.mul_assoc,← weighted_flip]
    exact null_rows _ _ _ _ y hy i
  obtain ⟨s,hs,hs'⟩ := field_exists p e.U e.left hx d
  obtain ⟨t,ht,ht'⟩ := field_exists q e.V e.right hy d
  refine ⟨I,inferInstance,s,t,e.size.trans (weighted_rank _ _ _),of_weighted ?_,
    hs'.trans ht'.symm,?_⟩
  · have he : L • (diagonal d * diagonal d) = diagonal e.σ := by
      rw [diagonal_mul_diagonal,← diagonal_smul]
      exact congrArg _ (funext fun i => by
        rw [Pi.smul_apply,smul_eq_mul,hd,mul_div_cancel₀ _ hl.ne'])
    refine e.split.trans ?_
    change _ = L • _
    rw [hs,ht,transpose_mul,diagonal_transpose,← Matrix.mul_assoc,
      Matrix.mul_assoc e.U (diagonal d),← Matrix.smul_mul,← Matrix.mul_smul,he]
  · rw [hs',trace_diagonal]
    simp only [hd,← sum_div]
    exact (congrArg (· / L) (svd_eq e).symm).trans (div_self hl.ne')

end LogRank.ScaleBalance
