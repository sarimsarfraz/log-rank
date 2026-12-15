module
public import LogRank.ScaleBridge.Pairing

/-! A numerical obstruction to the large-scale factorization. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge
open ScaleBalance ScaleNuclear ScaleTransfer ScaleAlgebra Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}
  {α C δ γ : ℝ} {n : ℕ} {Θ : Mat V}

variable {Z : Type} [Fintype Z]

/-- The algebraic estimate is required for possibly different coefficient
spaces on the two sides, with a common real target space. -/
def SquareBound : Prop :=
  ∀ {V W Z : Type} [Fintype V] [Fintype W] [Fintype Z] {n : ℕ},
    1 ≤ n → ∀ (A : Matrix (Graded W n) V ℝ) (B : Matrix (Graded Z n) V ℝ),
    ScaleAlgebra.Symmetric A → ScaleAlgebra.Symmetric B →
    ((2:ℝ)^(165*n^2))⁻¹ * nuclear (A * Bᵀ)^2 ≤ nuclear (square A * (square B)ᵀ)

def error (n : ℕ) : ℝ := ((2:ℝ)^(165*n^2))⁻¹ / 1024

lemma error_range (n : ℕ) : 0 < error n ∧ error n ≤ 1/1024 := by
  unfold error
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (by norm_num)⟩

lemma conflict (ha : SquareBound) (hn : 1 ≤ n)
    {A : Matrix (Graded W n) V ℝ} {B : Matrix (Graded Z n) V ℝ}
    (hA : ScaleAlgebra.Symmetric A) (hB : ScaleAlgebra.Symmetric B)
    (hx : 1/4 - 6*error n ≤ nuclear (A * Bᵀ))
    (hy : nuclear (square A * (square B)ᵀ) ≤ 7*error n) : False := by
  have he := error_range n
  have h₁ : (1/8:ℝ)^2 ≤ nuclear (A * Bᵀ)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h₂ := (ha hn A B hA hB).trans hy
  rw [show ((2:ℝ)^(165*n^2))⁻¹ = 1024 * error n by unfold error; ring] at h₂
  linarith only [h₂,he.1,mul_le_mul_of_nonneg_left h₁ he.1.le]

/-- The only two mathematical inputs for this implication are the field
model with a shared square and the graded coefficient inequality. -/
theorem from_model (ha : SquareBound) (hmodel : ScaleModel.Model α C)
    (hn : 9 ≤ n) (hk : 2 ≤ K)
    (hd : R ≤ (K^α)^n)
    (hc : exp (C * (log (2+n:ℝ))^2) * (2 + log (2/(error n)^2))^C ≤ log K)
    (he : 1/K^(1/4:ℝ) ≤ (error n)^2) (hu : R * exp (-(K^(1/4:ℝ))) ≤ 1/2)
    (hm : ∀ x y, (M x y)^2 = 1) (hr : (M.rank : ℝ) ≤ R) (p₀ : Law X) (q₀ : Law Y) :
    SongZhang.Bridge.Large M p₀ q₀ (ScaleBalance.charge K R + 4) := by
  let b := K^(1/4:ℝ)
  have hk' : 1 ≤ K := by linarith
  have hb : 1 ≤ b := one_le_rpow hk' (by norm_num)
  have hb' : b^4 ≤ K := by
    dsimp only [b]
    rw [← rpow_mul_natCast (by linarith : 0 ≤ K)]
    norm_num
  rcases dichotomy hm hr p₀ q₀ hb hb' hu with h|⟨p,q,I,_,s,t,Θ,L,hi,hL,hl,hΘ,hT,hg,hs,ht⟩
  · exact h
  have hi' := (Nat.cast_le.mpr hi).trans (hr.trans hd)
  obtain ⟨he₁,he₂⟩ := error_range n
  have he₃ : error n ^ 2 < 1 := by nlinarith
  obtain ⟨ρ,U,_,A,hρ,hA,ha₁,ha₂⟩ :=
    hmodel hn hk (sq_pos_of_pos he₁) he₃ hc hi' p (half s) (unit hs)
  obtain ⟨ν,Z,_,B,hν,hB,hb₁,hb₂⟩ :=
    hmodel hn hk (sq_pos_of_pos he₁) he₃ hc hi' q (half t) (unit ht)
  exact (conflict ha (by omega) hA hB
    (lower hΘ hT hs ht hρ hν ha₁ hb₁ he₁.le (by linarith) he)
    (upper hg hm hL hl (by linarith) hs ht hρ hν ha₂ hb₂ he₁.le (by linarith) he)).elim

end LogRank.ScaleBridge
