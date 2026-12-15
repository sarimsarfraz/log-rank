module
public import LogRank.TangentArity.Choice
public import LogRank.TangentChoice.CutSpec

/-! Geometric levels with polynomially bounded last index. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def stride : ℕ := 20000

lemma stride_le : (jump stride:ℝ) ≤ (3/2:ℝ)^50 := by
  norm_num [jump,stride]

lemma index_slope (t : ℕ) : ((jump stride ^ t:ℕ):ℝ) ≤ slope t ^ 50 := by
  rw [Nat.cast_pow,slope,← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) stride_le t

lemma choose_level {r : ℝ} (hr : 1 ≤ r) :
    ∃ N : ℕ, 32*(20*exponent r) ≤ slope N ∧ slope N ≤ 1000 * exponent r := by
  have hg := exponent_ge hr
  have h : ∃ n : ℕ, 32*(20*exponent r) ≤ slope n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (32*(20*exponent r)) (by norm_num : (1:ℝ) < 3/2)
    exact ⟨n,hn.le⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases he : Nat.find h with
  | zero => rw [slope,pow_zero]; linarith only [hg]
  | succ m =>
    have hm := lt_of_not_ge (Nat.find_min h (show m < Nat.find h by omega))
    rw [show slope (m+1) = slope m * (3/2) by rw [slope,slope,pow_succ]]
    linarith only [hm,hg]

lemma exponent_budget {r : ℝ} (hr : 1 ≤ r) : 1000 * exponent r ≤ (2+r)^100 := by
  have h₁ : 1000 * (10^6:ℝ)^6 ≤ (2+r)^94 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by linarith only [hr]) 94)
    norm_num
  rw [exponent,mul_pow,← mul_assoc,show 100 = 94+6 from rfl,pow_add]
  exact mul_le_mul h₁ (pow_le_pow_left₀ (by linarith only [hr])
    (by linarith only [hr]) 6) (by positivity) (by positivity)

/-- Both recurrence parameters lie in one fixed polynomial in the ratio. -/
structure Levels (r F : ℝ) (p N : ℕ) : Prop where
  dimension : 1 ≤ r
  ratio : r ≤ F
  large : 10^20 ≤ F
  order : 2 ≤ p
  cost : 10 * exponent r ≤ p
  bounded : (p:ℝ) ≤ F
  final : 32*(20*exponent r) ≤ slope N
  index : ((jump stride ^ N : ℕ):ℝ) ≤ F

def degree (C : ℝ) := 5000 + ⌈C⌉₊

theorem levels {r : ℝ} (hr : 1 ≤ r) (C : ℝ) :
    let F := (2+r)^(degree C)
    C ≤ F ∧ ∃ p N, Levels r F p N := by
  intro F
  have hg := exponent_ge hr
  have h₂ : (2:ℝ) ≤ 2+r := by linarith only [hr]
  have h₁ : (1:ℝ) ≤ 2+r := by linarith only [hr]
  have hF (i : ℕ) (hi : i ≤ degree C) : (2+r)^i ≤ F := pow_le_pow_right₀ h₁ hi
  have he : 1000 * exponent r ≤ F := (exponent_budget hr).trans (hF 100 (by unfold degree; omega))
  have hc : (⌈C⌉₊:ℝ) ≤ (2:ℝ)^⌈C⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  refine ⟨(Nat.le_ceil C).trans ((hc.trans (pow_le_pow_left₀ (by norm_num) h₂ _)).trans
    (hF _ (by unfold degree; omega))),?_⟩
  obtain ⟨N,hn,hu⟩ := choose_level hr
  have hp := Nat.le_ceil (10*exponent r)
  have hp' := Nat.ceil_lt_add_one (by linarith only [hg] : 0 ≤ 10 * exponent r)
  refine ⟨⌈10*exponent r⌉₊,N,hr,?_,?_,?_,hp,by linarith only [he,hg,hp'],hn,?_⟩
  · apply le_trans _ (hF 1 (by unfold degree; omega))
    rw [pow_one]
    linarith
  · apply le_trans _ (hF 100 (by unfold degree; omega))
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₂ 100)
    norm_num
  · have : (2:ℝ) ≤ (⌈10*exponent r⌉₊:ℝ) := by linarith only [hp,hg]
    exact_mod_cast this
  · refine (index_slope N).trans ?_
    refine (pow_le_pow_left₀ (zero_le_one.trans (slope_one N))
      (hu.trans (exponent_budget hr)) 50).trans ?_
    rw [← pow_mul]
    exact hF _ (by unfold degree; omega)
end LogRank.TangentArity.Cut
