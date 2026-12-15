module
public import LogRank.TangentArity.Regular
public import LogRank.ScaleCuts.Grid
public import LogRank.Stretched.Events

/-! A common budget for finite grids on the small spectral subspaces. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleCuts
variable {k q : ℝ} {Z I X : Type} [Fintype Z] [Fintype I] [Fintype X]
  {μ : Law X}

structure Room (k q : ℝ) : Prop where
  size : 100 ≤ q
  large : q^100000 ≤ k

namespace Room
variable (h : Room k q)
include h

lemma one : 1 ≤ q := by linarith only [h.size]
lemma pos : 0 < q := by linarith only [h.size]
lemma mono {m n : ℕ} (hm : m ≤ n) : q^m ≤ q^n := pow_le_pow_right₀ h.one hm

lemma next (m : ℕ) : 100*q^m ≤ q^(m+1) := by
  rw [pow_succ',mul_comm q]
  exact (mul_le_mul_of_nonneg_right h.size (pow_nonneg h.pos.le m)).trans_eq (mul_comm _ _)

lemma gridBound {n : ℕ} (hn : (n:ℝ) ≤ q^25) :
    ((width n (q^16) : ℝ))^n ≤ exp (q^100) := by
  have hq := h.pos
  have hx : (width n (q^16) : ℝ) ≤ q^45 := by
    refine (width_le _ (by positivity)).trans ?_
    have hs : (n:ℝ)+1 ≤ 2*q^25 := by linarith only [hn,one_le_pow₀ (n:=25) h.one]
    refine (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)) le_rfl).trans ?_
    rw [show 2*(2*q^25)*q^16 = 4*q^41 by ring]
    exact le_trans (by linarith only [one_le_pow₀ (n:=41) h.one])
      ((h.next 41).trans (h.mono (by decide : 42 ≤ 45)))
  have hp : 0 < (width n (q^16):ℝ) := by unfold width; positivity
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  refine (mul_le_mul_of_nonneg_left
    (((log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)).trans hx)
    (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ q^45)).trans ?_
  rw [← pow_add]
  exact h.mono (by decide)

theorem grid (hz : (Fintype.card Z:ℝ) ≤ q^25)
    (B : (Z → ℝ) → Prop) (hB : ∀ u, B u → vnorm u ≤ 1) :
    ∃ (J : Type) (_ : Fintype J) (w : J → Z → ℝ),
      (Fintype.card J:ℝ) ≤ exp (q^100) ∧ (∀ i, B (w i)) ∧
      ∀ z, B z → ∃ i, vnorm (w i - z) ≤ 1/q^16 := by
  have hp := h.pos
  obtain ⟨J,fJ,w,hw,hb,hz'⟩ := net (pow_pos hp 16) B hB
  refine ⟨J,fJ,w,le_trans ?_ (h.gridBound hz),hb,fun z hz => ?_⟩
  · exact_mod_cast hw
  obtain ⟨i,hi⟩ := hz' z hz
  exact ⟨i,(le_div_iff₀' (by positivity)).mpr hi⟩

lemma gridCost :
    exp (q^100) * (2*exp (-k*((1/q^8)/q^2)^2)) ≤ exp (-(q^80000)) := by
  have hp := h.pos
  have he : q^90001 ≤ k*((1/q^8)/q^2)^2 := by
    rw [show 1/q^8/q^2 = 1/q^10 by ring,div_pow,one_pow,← pow_mul,
      mul_one_div,le_div_iff₀ (by positivity),← pow_add]
    exact (h.mono (by decide)).trans h.large
  have ht : 100*q^90000 ≤ q^90001 := h.next 90000
  rw [mul_left_comm,← exp_add]
  refine (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1] :
    (2:ℝ) ≤ exp 1) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,neg_mul]
  linarith only [he,ht,h.mono (by decide : 100 ≤ 90000),
    h.mono (by decide : 80000 ≤ 90000),one_le_pow₀ (n:=90000) h.one]

end Room
end LogRank.TangentArity.Cut
