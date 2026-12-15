module
public import LogRank.TangentStates.Spec

/-! Group telescope with logarithmic dimension bounds and no padding. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

variable (a : Signal μ ι) (b : Signal μ κ) {L : ℝ}

lemma potential_first {d : ℕ} (hι : log (Fintype.card ι:ℝ) ≤ L)
    (hcard : log (Fintype.card κ:ℝ) ≤ d*L) :
    a.potential b d 1 ≤ 5 * d * L := by
  have hb := b.H_le.trans hcard
  have hs := a.S_mono b d 0 0 1
  have hm := a.S_mult b 1 0 d
  simp only [zero_add,add_zero,mul_zero,mul_one] at hs hm
  have h₁ : a.S b 1 0 = a.H := by rw [Signal.S_left]; exact a.ensemble.H_one
  have h₂ : a.S b 0 1 = b.H := by rw [Signal.S_right]; exact b.ensemble.H_one
  rw [Signal.potential,mul_one]
  rw [h₂] at hs
  have ht := mul_le_mul_of_nonneg_left (h₁.le.trans (a.H_le.trans hι)) (Nat.cast_nonneg (α := ℝ) d)
  linarith

theorem telescope {d J : ℕ} {c : ℝ} (hd : 0 < d)
    (hι : log (Fintype.card ι:ℝ) ≤ L)
    (hcard : log (Fintype.card κ:ℝ) ≤ d*L)
    (hg : ∀ j < J, ((2*d:ℕ)^j:ℝ) * c ≤ a.gain b ((2*d)^j)) :
    (J:ℝ) * c ≤ 5 * L := by
  have h (j : ℕ) (hj : j ≤ J) : a.potential b d ((2*d)^j) ≤
      ((2*d:ℕ)^j:ℝ) * (a.potential b d 1 - j*d*c) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',Nat.cast_succ]
      refine (a.potential_step b d _).trans ?_
      have h₁ := ih (Nat.le_of_succ_le hj)
      have h₂ := mul_le_mul_of_nonneg_left (hg j hj) (Nat.cast_nonneg (α := ℝ) d)
      push_cast
      push_cast at h₁ h₂
      have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂)
        (show (0:ℝ) ≤ 2*d by positivity)
      linarith
  have h₀ := le_trans (a.potential_nonneg b _ _) (h J le_rfl)
  have h' : 0 ≤ a.potential b d 1 - J*d*c :=
    nonneg_of_mul_nonneg_right h₀ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  linarith [potential_first a b hι hcard]

theorem grouped {G : Mat (ι × κ)} {ε : ℝ} {d J : ℕ}
    (hs : Gᵀ = G) (hi : G * G = G)
    (hd : 0 < d) (hι : log (Fintype.card ι:ℝ) ≤ L)
    (hcard : log (Fintype.card κ:ℝ) ≤ d*L)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hc : 3/4 ≤ μ.E (fun x => quad G (pairVec (a.v x) (b.v x))))
    (h : ∀ z, 0 < μ z →
      μ.prob (fun x => ε < quad G (pairVec (a.v x) (b.v z))) ≤ ε^((2*d)^J)) :
    (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ 5 * L := by
  apply telescope a b hd hι hcard
  intro j hj
  rw [← Nat.cast_pow]
  refine a.measure b (n := (2*d)^j) (yesNo G hs hi) he he' (by positivity) hc ?_
  intro z hz
  exact (h z hz).trans (pow_le_pow_of_le_one he.le he'
    (Nat.pow_le_pow_right (by positivity) hj.le))

end LogRank.TangentStates
