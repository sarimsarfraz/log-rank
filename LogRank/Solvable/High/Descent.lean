module
public import LogRank.Solvable.High.Drop
public import LogRank.Solvable.BiasProtocol

/-!
# Uniform descent and a protocol

The same threshold applies on every subgroup. This permits new choices
of the unitary Fourier table after each restriction. The cost here is
polynomial in the threshold B and in 1+log(r+1), uniformly in the size
of the group.
-/
@[expose] public section
noncomputable section
namespace LogRank.Solvable.High
open GroupEntropy GroupEntropy.Table GroupBranch Real
open scoped Classical

def Threshold (r : ℕ) (B : ℝ) : Prop :=
  ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]
    (P : Table G A) (f : G → Bool), (productMatrix f).rank ≤ r →
    P.DegreeNoFold (P.probability f) (P.active (value f)) B B⁻¹ → P.magnitude (value f) ≤ B

variable {r : ℕ} {B : ℝ}

theorem descent_aux (hb : 1 ≤ B) (ht : Threshold r B) (n : ℕ) :
    ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]
      (P : Table G A) (f : G → Bool), (productMatrix f).rank ≤ r →
      ⌊rounds P f r B⌋₊ = n →
      ConstantCoset f (6 * B^2 * rounds P f r B + 274 * B * scale r ^ 5) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G A _ _ _ _ P f hr hn
    have h₀ : 0 ≤ 6 * B^2 := by positivity
    by_cases hl : P.magnitude (value f) ≤ B
    · exact (low_poly P f hr hl).mono (le_add_of_nonneg_left (mul_nonneg h₀ (rounds_nn P f r hb)))
    obtain ⟨H,g,hH,hg⟩ := step P f hb hr (mt (ht G A P f hr) hl)
    let Q := unitaryTable H
    let F := GroupBranch.slice f H g
    have hlt : ⌊rounds Q F r B⌋₊ + 1 ≤ n := by
      rw [← hn]
      apply Nat.le_floor
      rw [Nat.cast_add,Nat.cast_one]
      exact (add_le_add (Nat.floor_le (rounds_nn Q F r hb)) le_rfl).trans hg
    have hnew := ih _ hlt H _ Q F ((slice_rank f H g).trans hr) rfl
    refine (ConstantCoset.prepend H g hnew).mono ?_
    linarith only [hH, mul_le_mul_of_nonneg_left hg h₀]

variable {G A : Type} [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]

theorem descent (hb : 1 ≤ B) (ht : Threshold r B)
    (P : Table G A) (f : G → Bool) (hr : (productMatrix f).rank ≤ r) :
    ConstantCoset f (346 * B^3 * scale r ^ 5) := by
  refine (descent_aux hb ht _ G A P f hr rfl).mono ?_
  have hh := mul_le_mul_of_nonneg_left (rounds_le P f hb hr) (show 0 ≤ 6 * B^2 by positivity)
  have hL : scale r ^ 2 ≤ scale r ^ 5 := pow_le_pow_right₀ (one_le_scale _) (by decide)
  have hB : B ≤ B^3 := by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 3)
  have h1 := mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hb) 3)
  have h2 := mul_le_mul_of_nonneg_right hB (pow_nonneg (scale_pos r).le 5)
  linarith only [hh,h1,h2]

omit [Fintype A] in
theorem protocol (hb : 1 ≤ B) (ht : Threshold r B)
    (f : G → Bool) (hr : (productMatrix f).rank ≤ r) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ 1390 * B^3 * scale r ^ 6 := by
  obtain ⟨n,hp,hc⟩ := protocol_of_cosets (B := 346 * B^3 * scale r ^ 5) f
    (fun _ _ _ _ _ _ => descent hb ht) hr
  refine ⟨n,hp,hc.trans ?_⟩
  have hL := one_le_scale r
  have hi : 1 ≤ B^3 * scale r ^ 5 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_pow₀ hL)
  have hj : 1 ≤ B^3 * scale r ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_pow₀ hL)
  have hm : (Nat.clog 2 r : ℝ) ≤ 2 * scale r := clog_le ((Products.rank_pos f).trans_le hr)
  have hc' : 346 * B^3 * scale r ^ 5 + 1 ≤ 347 * B^3 * scale r ^ 5 := by linarith only [hi]
  have he := mul_le_mul (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2 by norm_num))
    hc' (show 0 ≤ 346 * B^3 * scale r ^ 5 + 1 by linarith only [hi])
      (show 0 ≤ 2*(2*scale r) by linarith only [hL])
  linarith only [he,hj]

end LogRank.Solvable.High
