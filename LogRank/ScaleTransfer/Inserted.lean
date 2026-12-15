module

public import LogRank.ScaleTransfer.Padded

/-! Uniform error for all degrees of the polynomial division. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G X : Type} [Fintype H] [Fintype G] [Fintype X] {b k g g' s t ℓ : ℕ}
  {L : Gauge (Fin b → H)} {K : Gauge (Fin b → G)}
  {p : H → ℝ} {q : G → ℝ} {F F' M : ℝ} {S : Set (H → ℂ)} {T : Set (G → ℂ)}
  {z : H × G → ℂ} {v : X → H → ℂ} {w : X → G → ℂ}

def DivSize (M : ℝ) (b ℓ : ℕ) :=
  ∃ (N n : ℕ), (M^2+1)^n ≤ 2^ℓ ∧
    ∀ k, n ≤ k → PairSize (M^2+1) ((M^(b*N))^2) N k

lemma padded_power (h : Side L p F M S g) (h' : Side K q F' M T g')
    (hs : k*g ≤ s) (ht : k*g' ≤ t) (hsize : DivSize M b ℓ)
    (hz : cnorm z ≤ M^2)
    (htest : PairTest (localSet p F S) (localSet q F' T) z)
    (c : X → ℂ) :
    ‖∑ i, c i * padding p q v w s t i * (pair (v i) (w i) ⬝ᵥ z)^k‖ ≤
      2^ℓ * 16^k * cnorm (mix c (twoFilters L K v w (s+k) (t+k))) := by
  obtain ⟨N,n,hn,hbig⟩ := hsize
  have hb := padded_signal (v := v) (w := w) h h' s t k
  by_cases hk : n ≤ k
  · have hm := padded_moment (v := v) (w := w) h h' hs ht N
    have hM : ∀ d ∈ localSet p F S, cnorm d ≤ M^2+1 :=
      fun d hd => (h.size d hd).trans (by nlinarith only [sq_nonneg (M-1)])
    have hDE : ∀ d ∈ pairSet (localSet p F S) (localSet q F' T), cnorm d ≤ M^2+1-1 := by
      rintro _ ⟨d,hd,e,he,rfl⟩
      rw [cnorm_pair,add_sub_cancel_right,sq]
      exact mul_le_mul (h.size _ hd) (h'.size _ he) (cnorm_nn _)
        (by linarith only [h.radius])
    exact (pair_power (hbig k hk) (local_unit _ _ _) hM (local_phase _ _ h.phases)
      hDE (by rwa [add_sub_cancel_right]) htest hb hm c).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num))) (cnorm_nn _))
  have hl := hb.bound zero_le_one c
  rw [one_mul] at hl
  have he := cs (mix (fun i => c i * padding p q v w s t i)
    (fun i => pw k (pair (v i) (w i)))) (pw k z)
  simp only [mix_dot,dot_pw,cnorm_pw] at he
  refine he.trans ?_
  rw [mul_comm ((2:ℝ)^ℓ * 16^k)]
  have hc : cnorm z ^ k ≤ 2^ℓ :=
    (pow_le_pow_left₀ (cnorm_nn _) (by linarith only [hz] : cnorm z ≤ M^2+1) _).trans
      ((pow_le_pow_right₀ (by nlinarith only [sq_nonneg M]) (by omega)).trans hn)
  exact mul_le_mul hl (hc.trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num)))) (pow_nonneg (cnorm_nn _) _) (cnorm_nn _)

/-- The normalization used to make the division error geometric. -/
def boost : ℝ := 16000000

def decay : ℝ := 1/1000000

lemma boost_pos : 0 < boost := by norm_num [boost]

lemma decay_pos : 0 < decay := by norm_num [decay]

lemma decay_le : decay ≤ 1 := by norm_num [decay]

lemma insertion (h : Side L p F M S g) (h' : Side K q F' M T g')
    (hs : k*g ≤ s) (ht : k*g' ≤ t) (hsize : DivSize M b ℓ)
    (hz : cnorm ((boost:ℂ) • z) ≤ M^2)
    (htest : PairTest (localSet p F S) (localSet q F' T) ((boost:ℂ) • z))
    (c : X → ℂ) :
    ‖∑ i, c i * padding p q v w s t i * (pair (v i) (w i) ⬝ᵥ z)^k‖ ≤
      2^ℓ * decay^k * cnorm (mix c (twoFilters L K v w (s+k) (t+k))) := by
  have hh := padded_power (v := v) (w := w) h h' hs ht hsize hz htest c
  simp only [dotProduct_smul,smul_eq_mul,mul_pow,
    mul_left_comm _ ((boost:ℂ)^k),← mul_sum,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos boost_pos] at hh
  rw [← mul_le_mul_iff_right₀ (pow_pos boost_pos k),← mul_assoc,← mul_assoc,
    mul_right_comm _ _ (decay^k),← mul_pow,show boost * decay = 16 by norm_num [boost,decay],
    mul_comm ((16:ℝ)^k)]
  exact hh

end LogRank.ScaleTransfer.Coord
