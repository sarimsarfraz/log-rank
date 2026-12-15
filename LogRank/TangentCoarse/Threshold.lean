module
public import LogRank.TangentCoarse.Assembly

/-!
# Uniform two-scale threshold estimates
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter
variable {t : Tools}

namespace Plan
variable (p : Plan t)

def small := size p.K p.D p.δ
def total := p.small + log p.m₀ + 1/p.σ

lemma logK_nn : 0 ≤ log p.K := log_nonneg p.k1
lemma logM_nn : 0 ≤ log p.m₀ := log_nonneg p.m1
lemma loglog_nn : 0 ≤ log (2+log p.K) :=
  log_nonneg (by linarith only [p.logK_nn])

lemma logδ_nn : 0 ≤ log (2/p.δ) := log_nonneg (by
  rw [le_div_iff₀ p.hδ]
  linarith only [p.hδ'])

lemma small_ge : p.D ≤ p.small := by
  unfold small size
  linarith only [p.loglog_nn,p.logδ_nn]

lemma small_two : 2 ≤ p.small := p.hd.trans p.small_ge
lemma small_one : 1 ≤ p.small := p.d1.trans p.small_ge

lemma total_ge : p.small ≤ p.total := by
  have hs := p.hσ
  exact (le_add_of_nonneg_right p.logM_nn).trans (le_add_of_nonneg_right (by positivity))

lemma total_two : 2 ≤ p.total := p.small_two.trans p.total_ge
lemma total_one : 1 ≤ p.total := p.small_one.trans p.total_ge

lemma σ_le : p.σ ≤ 1/10^4 := by
  exact p.hσ'.trans (one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (by simp)))

def Large (n : ℕ) := p.small^n ≤ log p.m₀ ∧ p.total^n ≤ log p.K

lemma Large.down {p : Plan t} {i j : ℕ} (h : p.Large j) (hle : i ≤ j) : p.Large i :=
  ⟨(pow_le_pow_right₀ p.small_one hle).trans h.1,
    (pow_le_pow_right₀ p.total_one hle).trans h.2⟩

end Plan

def high (t : Tools) : Filter (Plan t) where
  sets := {S | ∃ n : ℕ, ∀ p : Plan t, p.Large n → p ∈ S}
  univ_sets := ⟨0,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨n,h⟩ hs
    exact ⟨n,fun p hp => hs (h p hp)⟩
  inter_sets := by
    rintro _ _ ⟨n,h⟩ ⟨m,g⟩
    exact ⟨n+m,fun p hp =>
      ⟨h p (hp.down (Nat.le_add_right _ _)),g p (hp.down (Nat.le_add_left _ _))⟩⟩

lemma high_iff {P : Plan t → Prop} :
    (∀ᶠ p in high t, P p) ↔ ∃ n : ℕ, ∀ p : Plan t, p.Large n → P p := Iff.rfl

lemma high_pow (n : ℕ) : ∀ᶠ p in high t, p.Large n :=
  high_iff.mpr ⟨n,fun _ h => h⟩

structure Base (t : Tools) where
  val : Plan t → ℝ
  ge : ∀ p, 2 ≤ val p

def arityBase (t : Tools) : Base t := ⟨fun p => 2+p.D,fun p => le_add_of_nonneg_right p.d0.le⟩
def seedBase (t : Tools) : Base t := ⟨Plan.small,Plan.small_two⟩
def trialBase (t : Tools) : Base t := ⟨Plan.total,Plan.total_two⟩

lemma Base.one (w : Base t) (p : Plan t) : 1 ≤ w.val p := by linarith only [w.ge p]

structure Poly (w : Base t) (f : Plan t → ℝ) : Prop where
  nn : ∀ᶠ p in high t, 0 ≤ f p
  bound : ∃ n : ℕ, ∀ᶠ p in high t, f p ≤ w.val p ^ n

structure Factor (w : Base t) (f : Plan t → ℝ) : Prop where
  ge : ∀ᶠ p in high t, 1 ≤ f p
  cost : Poly w (fun p => log (f p))

abbrev SmallCost := Factor (seedBase t)
abbrev Moderate := Factor (trialBase t)

variable {w w' : Base t} {f g : Plan t → ℝ} {k : Plan t → ℕ} {a : ℝ}

namespace Poly

lemma cnst (w : Base t) (ha : 0 ≤ a) : Poly w (fun _ => a) := by
  refine ⟨Eventually.of_forall fun _ => ha,⌈a⌉₊,Eventually.of_forall fun p =>
    (Nat.le_ceil a).trans ?_⟩
  have h : (⌈a⌉₊:ℝ) ≤ (2:ℝ)^⌈a⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h.trans (pow_le_pow_left₀ (by norm_num) (w.ge p) _)

lemma le (h : Poly w g) (hf : ∀ᶠ p in high t, 0 ≤ f p) (hle : ∀ᶠ p in high t, f p ≤ g p) :
    Poly w f := by
  obtain ⟨n,hn⟩ := h.bound
  exact ⟨hf,n,(hle.and hn).mono fun _ hh => hh.1.trans hh.2⟩

lemma below (h : Poly w g) (hf : ∀ p, 0 ≤ f p) (hle : ∀ p, f p ≤ g p) : Poly w f :=
  h.le (Eventually.of_forall hf) (Eventually.of_forall hle)

lemma basic (w : Base t) : Poly w w.val :=
  ⟨Eventually.of_forall fun p => zero_le_one.trans (w.one p),1,
    Eventually.of_forall fun _ => (pow_one _).ge⟩

lemma add (h : Poly w f) (g' : Poly w g) : Poly w (fun p => f p + g p) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := g'.bound
  refine ⟨(h.nn.and g'.nn).mono fun _ hh => add_nonneg hh.1 hh.2,n+m+1,?_⟩
  filter_upwards [hn,hm] with p h₁ h₂
  have h₁' := h₁.trans (pow_le_pow_right₀ (w.one p) (Nat.le_add_right n m))
  have h₂' := h₂.trans (pow_le_pow_right₀ (w.one p) (Nat.le_add_left m n))
  rw [pow_succ]
  linarith only [h₁',h₂',mul_le_mul_of_nonneg_left (w.ge p)
    (pow_nonneg (zero_le_one.trans (w.one p)) (n+m))]

lemma mul (h : Poly w f) (g' : Poly w g) : Poly w (fun p => f p * g p) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := g'.bound
  refine ⟨(h.nn.and g'.nn).mono fun _ hh => mul_nonneg hh.1 hh.2,n+m,?_⟩
  filter_upwards [hn,hm,g'.nn] with p h₁ h₂ hg
  rw [pow_add]
  exact mul_le_mul h₁ h₂ hg (pow_nonneg (zero_le_one.trans (w.one p)) _)

lemma pow (h : Poly w f) (n : ℕ) : Poly w (fun p => f p ^ n) := by
  obtain ⟨m,hm⟩ := h.bound
  refine ⟨h.nn.mono fun _ hh => pow_nonneg hh _,m*n,?_⟩
  filter_upwards [hm,h.nn] with p h₁ h₂
  rw [pow_mul]
  exact pow_le_pow_left₀ h₂ h₁ n

lemma enlarge (h : Poly w f) (hg : Poly w' w.val) : Poly w' f := by
  obtain ⟨n,hn⟩ := h.bound
  exact (hg.pow n).le h.nn hn

lemma div (h : Poly w f) (ha : 0 ≤ a) : Poly w (fun p => f p/a) := by
  simpa only [div_eq_mul_inv] using h.mul (cnst w (inv_nonneg.mpr ha))

lemma ceil (h : Poly w f) : Poly w (fun p => (⌈f p⌉₊:ℝ)) :=
  (h.add (cnst w zero_le_one)).le (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (h.nn.mono fun _ hh => (Nat.ceil_lt_add_one hh).le)

lemma factor (h : Poly w f) (h₁ : ∀ᶠ p in high t, 1 ≤ f p) : Factor w f :=
  ⟨h₁,h.le (h₁.mono fun _ hh => log_nonneg hh) (h₁.mono fun _ hh =>
    (log_le_sub_one_of_pos (zero_lt_one.trans_le hh)).trans (sub_le_self _ zero_le_one))⟩

lemma exp (h : Poly w f) : Factor w (fun p => Real.exp (f p)) :=
  ⟨h.nn.mono fun _ hh => one_le_exp_iff.mpr hh,by simpa only [log_exp] using h⟩

lemma small (h : Poly (arityBase t) f) : Poly (seedBase t) f := by
  refine h.enlarge (((cnst (seedBase t) (by norm_num : (0:ℝ) ≤ 2)).add
    (basic (seedBase t))).below (fun p => ?_) (fun p => ?_))
  · exact zero_le_one.trans ((arityBase t).one p)
  · exact add_le_add le_rfl p.small_ge

lemma big (h : Poly (seedBase t) f) : Poly (trialBase t) f :=
  h.enlarge ((basic _).below (fun p => zero_le_one.trans p.small_one) Plan.total_ge)

lemma first (h : Poly (seedBase t) f) : ∀ᶠ p in high t, f p ≤ log p.m₀ := by
  obtain ⟨n,hn⟩ := h.bound
  filter_upwards [hn,high_pow n] with p hh hp
  exact hh.trans hp.1

lemma second (h : Poly (trialBase t) f) : ∀ᶠ p in high t, f p ≤ log p.K := by
  obtain ⟨n,hn⟩ := h.bound
  filter_upwards [hn,high_pow n] with p hh hp
  exact hh.trans hp.2

end Poly
end LogRank.TangentCoarse

