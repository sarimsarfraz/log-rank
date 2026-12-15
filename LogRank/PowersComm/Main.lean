module

public import LogRank.PowersComm.MainStep

/-!
# A single tensor rank controls communication through the cube-root estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.Powers
open Entropy Entropy.Law PowersRank PowersPeel Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
  {M : Matrix X Y ℝ} {S : Finset X} {T : Finset Y}
  {m R s b : ℕ} {U V L A B C : ℝ}

def principal (C : ℝ) (m b R : ℕ) :=
  (2*(m:ℝ)) ^ C * rootCost m b * height R ^ 7

lemma terminal_root (hm : 1 ≤ m) (hb : 1 ≤ b) (hs : 2 ≤ s) (hc : 10^9 ≤ C)
    (ht : log (s:ℝ) ≤ threshold m b) :
    (s:ℝ)^(1/3:ℝ) ≤ (2*(m:ℝ))^C * rootCost m b := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [rpow_def_of_pos (Nat.cast_pos.mpr (show 0 < s by omega)),rootCost,
    rpow_def_of_pos (by positivity : (0:ℝ)<2*m),rpow_def_of_pos (Nat.cast_pos.mpr hb),
    ← exp_add,exp_le_exp]
  have hh : 0 ≤ height m := by linarith only [height_half hm]
  unfold threshold at ht
  change _ ≤ height m * C + _
  rw [show log (b:ℝ) * (1/(3*m)) = (log (b:ℝ) / m) / 3 by field_simp]
  linarith only [ht,hh,mul_le_mul_of_nonneg_left hc hh]

lemma principal_ge (hm : 1 ≤ m) (hb : 1 ≤ b) (hr : 2 ≤ R) (hc : 10^9 ≤ C) :
    rootCost m b * height R^2 ≤ principal C m b R := by
  have hm₁ : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hh : 1 ≤ (2*(m:ℝ)) ^ C :=
    one_le_rpow (by linarith only [hm₁]) (by linarith only [hc])
  have hp := root_ge hb m
  have hL := height_one hr
  exact mul_le_mul (le_mul_of_one_le_left (by linarith) hh)
    (pow_le_pow_right₀ hL (by decide)) (by positivity) (by positivity)

lemma main_absorb (hm : 1 ≤ m) (hr : 2 ≤ R) (hc : 10^9 ≤ C) :
    exp (10^4 * complexity m R) * height R ^ 2 ≤ exp (C * complexity m R) := by
  have hL := height_one hr
  have hJ := height_half hm
  have hs : √(height R) ≤ 2 * complexity m R := by
    rw [complexity,← sqrt_sq (by norm_num : (0:ℝ) ≤ 2),← sqrt_mul (by norm_num)]
    apply sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left hJ (show 0 ≤ height R by linarith),hL]
  refine (mul_le_mul_of_nonneg_left (power_absorb (by linarith only [hL])) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [hs,mul_le_mul_of_nonneg_right hc (complexity_pos m R),complexity_pos m R]

lemma main_cost {c : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hr : 2 ≤ R)
    (hc : 1 ≤ c) (hc' : c + 10^9 ≤ C) :
    c * principal C m b R + 10^5 * effort m R b * height R ^ 2 ≤
      C * (principal C m b R + exp (C * complexity m R)) := by
  have hh : 10^9 ≤ C := by linarith only [hc,hc']
  have hl := principal_ge hm hb hr hh
  have hp : 0 ≤ principal C m b R :=
    le_trans (mul_nonneg (zero_le_one.trans (root_ge hb m)) (sq_nonneg _)) hl
  have hz := exp_pos (C * complexity m R)
  unfold effort
  linarith only [hl,main_absorb hm hr hh,hp,hz,
    mul_le_mul_of_nonneg_right hc' hp,mul_le_mul_of_nonneg_right hh hz.le]

def General (c : ℝ) :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → Ternary g →
    ∀ f : X → Y → Bool, 1 ≤ (encoding g f).rank →
      ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤
        c * ((encoding g f).rank:ℝ)^(1/3:ℝ) * height (encoding g f).rank^7

lemma main_terminal {c : ℝ} (hc : 1 ≤ c) (cube : General c)
    (hi : Function.Injective g) (hg : Ternary g) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hs : 2 ≤ rankOn (encoding g f) S T) (hsR : rankOn (encoding g f) S T ≤ R)
    (hC : 10^9 ≤ C) (ht : log (rankOn (encoding g f) S T:ℝ) ≤ threshold m b) :
    Terminal f S T (c * principal C m b R) := by
  let s := rankOn (encoding g f) S T
  have hp : 0 < s := Nat.lt_of_lt_of_le (by decide) hs
  obtain ⟨n,hn,hcost⟩ := cube g hi hg (fun x : S => fun y : T => f x y) hp
  have ht' := box_nonempty (M := (encoding g f)ᵀ) (S := T) (T := S)
    (by rw [rankOn_transpose]; exact hp)
  refine ⟨n,on_of_subprotocol (box_nonempty hp) ht' hn,hcost.trans ?_⟩
  change c * (s:ℝ)^(1/3:ℝ) * height s ^ 7 ≤ _
  have h₁ := terminal_root hm hb hs hC ht
  have h₂ := height_mono hp hsR
  have h₃ := height_one hs
  unfold principal
  rw [← mul_assoc c]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by linarith))
    (pow_le_pow_left₀ (by linarith only [h₃]) h₂ 7) (by positivity)
    (by have := root_ge hb m; positivity)

theorem power_bound (red : RankReduction) (it : Iterate) (cube : CubeRoot) : PowerBound := by
  obtain ⟨c,hc,hcube⟩ := cube
  let C := c + 10^9
  have hC : 10^9 ≤ C := by unfold C; linarith only [hc]
  refine ⟨C,by linarith only [hC],?_⟩
  intro X Y _ _ g hi hg f m M R b hr hm
  have hR : R ≤ b := rank_le_degree M hm
  have hb : 1 ≤ b := by omega
  have hp : 0 ≤ principal C m b R :=
    le_trans (mul_nonneg (zero_le_one.trans (root_ge hb m)) (sq_nonneg _))
      (principal_ge hm hb hr hC)
  have hstep (S : Finset X) (T : Finset Y) (hs : 2 ≤ rankOn M S T) :
      Terminal f S T (c * principal C m b R) ∨
      Drop M S T (100 * effort m R b * height R) := by
    have hsR : rankOn M S T ≤ R := rank_on_le M S T
    by_cases ht : log (rankOn M S T:ℝ) ≤ threshold m b
    · exact Or.inl (main_terminal hc hcube hi hg hm hb hs hsR hC ht)
    obtain ⟨U,h,hu,hn⟩ := main_step hm hs hsR hR (not_le.mp ht)
    have hM : IntegerMatrix M := fun x y => hg (f x y)
    rcases red.both hM S T h.large h.lower h.upper h.degree h.grows with hz|hz
    · exact Or.inr (hz.mono (penalty_le hs hsR hu))
    have hpos := degree_pos (box M S T) hm (by exact Nat.lt_of_lt_of_le (by decide) hs)
    have hle : degree (box M S T) m ≤ b := degree_submatrix_le M m _ _
    exact (hn.not_ge ((sub_le_sub_left (log_le_log hpos (Nat.cast_le.mpr hle)) _).trans hz)).elim
  obtain ⟨n,hn,hcost⟩ := run it hi hr (effort_ge hb m R)
    (mul_nonneg (zero_le_one.trans hc) hp) hstep
  exact ⟨n,hn,hcost.trans (main_cost hm hb hr hc le_rfl)⟩

end LogRank.Powers
