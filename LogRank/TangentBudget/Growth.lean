module

public import LogRank.TangentBudget.Threshold

/-!
# Elementary rules for polynomial and exponential size bounds
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter

/-- Nonnegative and dominated by a fixed power of D plus a log-log term. -/
structure Poly (f : Regime → ℝ) : Prop where
  nn : ∀ q, 0 ≤ f q
  bound : ∃ n : ℕ, ∀ q, f q ≤ q.size^n

/-- A factor at least one with polynomial logarithm. -/
structure Moderate (f : Regime → ℝ) : Prop where
  ge : ∀ q, 1 ≤ f q
  cost : Poly (fun q => log (f q))

variable {f g : Regime → ℝ} {k : Regime → ℕ} {a : ℝ}

namespace Poly

lemma cnst (ha : 0 ≤ a) : Poly (fun _ => a) := by
  refine ⟨fun _ => ha,⌈a⌉₊,fun q => (Nat.le_ceil a).trans ?_⟩
  have h : (⌈a⌉₊:ℝ) ≤ (2:ℝ)^⌈a⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [q.size_ge]) _)

lemma le (h : Poly g) (hf : ∀ q, 0 ≤ f q) (hfg : ∀ q, f q ≤ g q) : Poly f := by
  obtain ⟨n,hn⟩ := h.bound
  exact ⟨hf,n,fun q => (hfg q).trans (hn q)⟩

lemma dim : Poly (fun q => (q.D:ℝ)) :=
  ⟨fun _ => by positivity,1,fun q => by
    rw [pow_one]; unfold Regime.size; linarith [q.loglog_nn]⟩

lemma loglog : Poly (fun q => log (2+log q.K)) :=
  ⟨Regime.loglog_nn,1,fun q => by rw [pow_one]; unfold Regime.size; linarith [q.cast]⟩

lemma add (hf : Poly f) (hg : Poly g) : Poly (fun q => f q + g q) := by
  obtain ⟨n,hn⟩ := hf.bound
  obtain ⟨m,hm⟩ := hg.bound
  refine ⟨fun q => add_nonneg (hf.nn q) (hg.nn q),n+m+1,fun q => ?_⟩
  have h₁ := (hn q).trans (pow_le_pow_right₀ q.size_one (Nat.le_add_right n m))
  have h₂ := (hm q).trans (pow_le_pow_right₀ q.size_one (Nat.le_add_left m n))
  rw [pow_succ]
  nlinarith only [h₁,h₂,q.size_ge,one_le_pow₀ (n := n+m) q.size_one]

lemma mul (hf : Poly f) (hg : Poly g) : Poly (fun q => f q * g q) := by
  obtain ⟨n,hn⟩ := hf.bound
  obtain ⟨m,hm⟩ := hg.bound
  exact ⟨fun q => mul_nonneg (hf.nn q) (hg.nn q),n+m,fun q =>
    (mul_le_mul (hn q) (hm q) (hg.nn q) ((hf.nn q).trans (hn q))).trans_eq
      (pow_add _ _ _).symm⟩

lemma pow (h : Poly f) (n : ℕ) : Poly (fun q => f q ^ n) := by
  obtain ⟨m,hm⟩ := h.bound
  exact ⟨fun q => pow_nonneg (h.nn q) _,m*n,fun q =>
    (pow_le_pow_left₀ (h.nn q) (hm q) n).trans_eq (pow_mul _ _ _).symm⟩

lemma div (h : Poly f) (ha : 0 ≤ a) : Poly (fun q => f q / a) := by
  simpa only [div_eq_mul_inv] using h.mul (cnst (inv_nonneg.mpr ha))

lemma ceil (h : Poly f) : Poly (fun q => (⌈f q⌉₊:ℝ)) :=
  (h.add (cnst zero_le_one)).le (fun _ => by positivity)
    (fun q => (Nat.ceil_lt_add_one (h.nn q)).le)

lemma logarithm (h : Poly f) (h₁ : ∀ q, 1 ≤ f q) : Poly (fun q => log (f q)) :=
  h.le (fun q => log_nonneg (h₁ q)) fun q =>
    (log_le_sub_one_of_pos (zero_lt_one.trans_le (h₁ q))).trans (sub_le_self _ zero_le_one)

lemma moderate (hf : Poly f) (h₁ : ∀ q, 1 ≤ f q) : Moderate f :=
  ⟨h₁,hf.logarithm h₁⟩

lemma exponential (h : Poly f) : Moderate (fun q => exp (f q)) :=
  ⟨fun q => one_le_exp_iff.mpr (h.nn q),by simpa only [log_exp] using h⟩

lemma room (h : Poly f) : ∀ᶠ q in large, f q ≤ log q.K := by
  obtain ⟨n,hn⟩ := h.bound
  exact (large_size n).mono fun q ht => (hn q).trans ht

end Poly

namespace Moderate

lemma pos (h : Moderate f) (q : Regime) : 0 < f q := zero_lt_one.trans_le (h.ge q)

lemma cnst (ha : 1 ≤ a) : Moderate (fun _ => a) :=
  (Poly.cnst (zero_le_one.trans ha)).moderate fun _ => ha

lemma le (h : Moderate g) (hf : ∀ q, 1 ≤ f q) (hfg : ∀ q, f q ≤ g q) : Moderate f :=
  ⟨hf,h.cost.le (fun q => log_nonneg (hf q))
    (fun q => log_le_log (zero_lt_one.trans_le (hf q)) (hfg q))⟩

lemma mul (hf : Moderate f) (hg : Moderate g) : Moderate (fun q => f q * g q) := by
  refine ⟨fun q => one_le_mul_of_one_le_of_one_le (hf.ge q) (hg.ge q),?_⟩
  simp only [log_mul (hf.pos _).ne' (hg.pos _).ne']
  exact hf.cost.add hg.cost

lemma add (hf : Moderate f) (hg : Moderate g) : Moderate (fun q => f q + g q) := by
  refine ((cnst (by norm_num : (1:ℝ) ≤ 2)).mul (hf.mul hg)).le
    (fun q => (hf.ge q).trans (le_add_of_nonneg_right (hg.pos _).le)) ?_
  intro q
  linarith only [le_mul_of_one_le_left (hg.pos q).le (hf.ge q),
    le_mul_of_one_le_right (hf.pos q).le (hg.ge q)]

lemma ceil (h : Moderate f) : Moderate (fun q => (⌈f q⌉₊:ℝ)) :=
  (h.add (cnst le_rfl)).le (fun q => (h.ge q).trans (Nat.le_ceil _))
    (fun q => (Nat.ceil_lt_add_one (h.pos q).le).le)

lemma power (hf : Moderate f) (hk : Poly (fun q => (k q:ℝ))) :
    Moderate (fun q => f q ^ k q) := by
  refine ⟨fun q => one_le_pow₀ (hf.ge q),?_⟩
  simp only [log_pow]
  exact hk.mul hf.cost

lemma pow (hf : Moderate f) (n : ℕ) : Moderate (fun q => f q ^ n) :=
  hf.power (k := fun _ => n) (Poly.cnst (by positivity))

lemma rpow (hf : Moderate f) (hg : Poly g) : Moderate (fun q => f q ^ g q) := by
  refine ⟨fun q => one_le_rpow (hf.ge q) (hg.nn q),?_⟩
  simp only [log_rpow (hf.pos _)]
  exact hg.mul hf.cost

lemma room (h : Moderate f) (ha : 0 < a) : ∀ᶠ q in large, f q ≤ q.K^a := by
  filter_upwards [(h.cost.div ha.le).room] with q hq
  rw [← log_le_log_iff (h.pos q) (rpow_pos_of_pos q.pos _),log_rpow q.pos,mul_comm]
  exact (div_le_iff₀ ha).mp hq

lemma narrow (h : Moderate f) (hg : Poly g) (hp : ∀ q, 0 < g q) :
    ∀ᶠ q in large, f q ≤ q.K^(g q)⁻¹ := by
  filter_upwards [(h.cost.mul hg).room] with q hq
  rw [← log_le_log_iff (h.pos q) (rpow_pos_of_pos q.pos _),log_rpow q.pos,mul_comm,
    ← div_eq_mul_inv,le_div_iff₀ (hp q)]
  exact hq

end Moderate

end LogRank.TangentBudget
