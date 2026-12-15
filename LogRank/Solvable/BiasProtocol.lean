module
public import LogRank.Solvable.BiasBounds
public import LogRank.GroupProtocol.Step
public import LogRank.GroupFourier.Descent

/-!
# A protocol for solvable groups with bounded Fourier weight

Use a uniform coset cost while the rank drops from at most 2ⁿ to at
most 2ⁿ⁻¹. The Fourier weight bound is inherited by all two-sided
translated restrictions.
-/

@[expose] public section
noncomputable section
namespace LogRank.Solvable
open GroupEntropy GroupEntropy.Table GroupBranch Real
open scoped Classical

/-- A uniform coset bound for functions on all finite solvable groups
with the stated rank and weight bounds. -/
def CosetBudget (r : ℕ) (C B : ℝ) : Prop :=
  ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]
    (P : Table G A) (f : G → Bool),
    (productMatrix f).rank ≤ r → P.magnitude (value f) ≤ C → ConstantCoset f B

variable {r : ℕ} {C B : ℝ}

theorem protocol_aux (h : CosetBudget r C B) (n : ℕ) :
    ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]
      (P : Table G A) (f : G → Bool), (productMatrix f).rank ≤ r →
      P.magnitude (value f) ≤ C → (productMatrix f).rank ≤ 2^n →
      Protocol (fun x y => f (x*y)) (2 + n * (2 * ⌊B+1⌋₊)) := by
  induction n with
  | zero =>
    intro G A _ _ _ _ P f _ _ hn
    have h₀ := Products.rank_pos f
    rw [pow_zero] at hn
    simpa only [zero_mul, add_zero] using rank_one_protocol f (by omega)
  | succ n ih =>
    intro G A _ _ _ _ P f hr hl hn
    obtain ⟨g,H,hg,hH⟩ := h G A P f hr hl
    let k := 2 + n * (2 * ⌊B+1⌋₊)
    have hm : Nat.clog 2 H.index ≤ ⌊B+1⌋₊ :=
      Nat.le_floor ((ceil_bits Subgroup.index_pos).trans (add_le_add hH le_rfl))
    refine (constant_coset_step f g H hg k ?_).mono ?_
    · intro u v h'
      let F (x : H) := f (u * x * v)
      have hr' : (productMatrix F).rank ≤ r := (product_rank_restriction f u v H).trans hr
      have hl' : (unitaryTable H).magnitude (value F) ≤ C :=
        (P.magnitude_cut (unitaryTable H) (value f) u v).trans hl
      refine ih H _ (unitaryTable H) F hr' hl' ?_
      rw [pow_succ] at hn
      change 2 * (productMatrix F).rank ≤ (productMatrix f).rank + 1 at h'
      omega
    unfold k
    rw [Nat.succ_mul n]
    omega

variable {G A : Type} [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]

theorem protocol_of_budget (P : Table G A) (f : G → Bool)
    (h : CosetBudget r C B) (hr : (productMatrix f).rank ≤ r)
    (hl : P.magnitude (value f) ≤ C) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n : ℝ) ≤ 2 + 2 * Nat.clog 2 r * (B + 1) := by
  refine ⟨_, protocol_aux h _ G A P f hr hl (hr.trans (Nat.le_pow_clog (by decide) r)), ?_⟩
  obtain ⟨g,H,hg,hH⟩ := h G A P f hr hl
  have hb := (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 H.index)).trans
    ((ceil_bits Subgroup.index_pos).trans (add_le_add hH (le_refl 1)))
  rw [Nat.cast_add, Nat.cast_two, Nat.cast_mul, Nat.cast_mul, Nat.cast_two]
  linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le hb)
    (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 r))]


lemma clog_le {r : ℕ} (hr : 0 < r) :
    (Nat.clog 2 r : ℝ) ≤ 2 * (1 + log ((r:ℝ)+1)) := by
  have hp := GroupEntropy.half_le_log_two
  have h : bits r ≤ 2 * log (r:ℝ) := by
    apply (div_le_iff₀ (show 0 < log 2 by linarith only [hp])).mpr
    linarith only [mul_le_mul_of_nonneg_left hp (log_natCast_nonneg r)]
  linarith only [ceil_bits hr,h,log_rank_mono r]

/-- A communication bound linear in total Fourier weight and
polynomial in the logarithm of the multiplication matrix rank. -/
theorem low_protocol (P : Table G A) (f : G → Bool)
    (hr : (productMatrix f).rank ≤ r) (hl : P.magnitude (value f) ≤ C) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n : ℝ) ≤ 1102 * C * (1 + log ((r:ℝ) + 1))^6 := by
  let L := 1 + log ((r:ℝ) + 1)
  have h : CosetBudget r C (274 * C * L^5) := by
    intro G A _ _ _ _ Q F hR hL
    exact low_poly Q F hR hL
  obtain ⟨n,hp,hc⟩ := protocol_of_budget P f h hr hl
  refine ⟨n,hp,hc.trans ?_⟩
  have hL : 1 ≤ L := le_add_of_nonneg_right (log_nonneg (by simp))
  have hC := (P.magnitude_one f).trans hl
  have hi : 1 ≤ C*L^5 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  have hj : 1 ≤ C*L^6 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  have hm : (Nat.clog 2 r : ℝ) ≤ 2*L := clog_le ((Products.rank_pos f).trans_le hr)
  have hc' : 274*C*L^5 + 1 ≤ 275*C*L^5 := by linarith only [hi]
  have he := mul_le_mul (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2 by norm_num))
    hc' (show 0 ≤ 274*C*L^5 + 1 by linarith only [hi]) (show 0 ≤ 2*(2*L) by linarith only [hL])
  change _ ≤ 1102*C*L^6
  linarith only [he,hj]


/-- Convert a uniform constant-coset bound up to rank r directly
to a protocol bound. No weight condition is needed in this form. -/
theorem protocol_of_cosets (f : G → Bool)
    (h : ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]
      (_ : Table G A) (f : G → Bool), (productMatrix f).rank ≤ r → ConstantCoset f B)
    (hr : (productMatrix f).rank ≤ r) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n : ℝ) ≤ 2 + 2 * Nat.clog 2 r * (B + 1) := by
  refine protocol_of_budget (unitaryTable G) f ?_ hr le_rfl
  intro H A _ _ _ _ P F hR _
  exact h H A P F hR

end LogRank.Solvable
