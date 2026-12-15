module
public import LogRank.CharacterMonoid.Conflict
public import LogRank.GroupEntropy.Penalty

/-!
# Charging collisions

The cost of a word is the failure indicator plus its gain in log
fiber mass. Every nontrivial collision pays at least one between
the two words, and the expected cost is uniformly small.
-/
@[expose] public section
noncomputable section
namespace LogRank.CharacterMonoid
open GroupEntropy Interaction Finset
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
open Entropy Tensor Real
open scoped Classical
variable {r n : ℕ} {K : ℝ} {S : Finset A} {μ : Law A} {H : Subgroup G}

open Key MonoidHeat

def Pays {M : Type} [Fintype M] [AddCommMonoid M] (w : Law M) (a b : M) (c : M → ℝ) : Prop :=
  (∀ x, 0 < w x → 0 ≤ c x) ∧
  ∀ x y, 0 < w x → 0 < w y → x+a = y+b → ¬ (a=b ∧ x=y) → 1 ≤ c x + c y

lemma Pays.separation {M : Type} [Fintype M] [AddCommMonoid M] {w : Law M} {a b : M}
    {c : M → ℝ} (h : Pays w a b c) (hne : a ≠ b) :
    aff (shift w a) (shift w b)^2 ≤ 4 * w.E c := by
  apply cost_aff w (fun x => Law.atom (x+a)) (fun y => Law.atom (y+b)) c h.1
  intro x y z hx hy hx' hy'
  have hs : z = x+a := by by_contra he; simp [Law.atom,he] at hx'
  have ht : z = y+b := by by_contra he; simp [Law.atom,he] at hy'
  exact h.2 x y hx hy (hs.symm.trans ht) (fun e => hne e.1)

lemma Pays.decode {M : Type} [Fintype M] [AddCommMonoid M] {w : Law M} {a : M}
    {c : M → ℝ} (h : Pays w a a c) :
    ∃ d : M → M, w.prob (fun x => d (a+x) ≠ x) ≤ 2 * w.E c := by
  let good (x : M) := 0 < w x ∧ c x < 1/2
  let d (z : M) : M := if hh : ∃ x, good x ∧ a+x=z then hh.choose else 0
  have hdec (x : M) (hx : good x) : d (a+x) = x := by
    have ht : ∃ y, good y ∧ a+y=a+x := ⟨x,hx,rfl⟩
    dsimp only [d]
    rw [dite_eq_left ht]
    obtain ⟨hy,he⟩ := ht.choose_spec
    by_contra hne
    have h₁ := h.2 _ _ hy.1 hx.1 ((add_comm _ _).trans (he.trans (add_comm _ _)))
      (fun e => hne e.2)
    linarith only [hy.2,hx.2,h₁]
  refine ⟨d,?_⟩
  rw [Law.prob_E,← Law.E_mul_left]
  refine w.E_mono fun x hx => ?_
  split
  · rename_i he
    have hh : 1/2 ≤ c x := le_of_not_gt fun hl => he (hdec x ⟨hx,hl⟩)
    linarith only [hh]
  exact mul_nonneg (by norm_num) (h.1 _ hx)

lemma inv_mono {a b : ℕ} (hk : 1 ≤ K) (hab : a ≤ b) :
    (K^b)⁻¹ ≤ (K^a)⁻¹ :=
  by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hk) a)
      (pow_le_pow_right₀ hk hab)

lemma scale_inv {a b : ℕ} {u : ℝ} (hk : 1 ≤ K) (hu : u ≤ K) (hab : a < b) :
    u * (K^b)⁻¹ ≤ (K^a)⁻¹ := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact scaled hk hu hab

namespace Data
variable (h : Data P μ S r K) [Fact (Sections.Small G (K^7))]
include h

theorem pay {ν : Law (Key P)} (hν : StepLaw P μ ν) (hn : (n:ℝ) ≤ K^3)
    (hh : Preferred (walk ν n) K H) {F : Finset A} (hf : P.DegreeReps H S F)
    {a b : A} (ha : a ∈ F) (hb : b ∈ F) :
    ∃ c, Pays (walk ν n) (letter a) (letter b) c ∧ (walk ν n).E c ≤ (K^78)⁻¹ := by
  obtain ⟨D,hd,hD,hdet⟩ := h.joint_test hf ha hb hn
  have hD' : log D.index ≤ K^300 := by
    linarith only [hD,hh.1,pow_le_pow_right₀ h.hk (show 121 ≤ 206 by decide),
      scaled (a:=206) (b:=300) h.hk (show 2 ≤ K by linarith only [h.big]) (by decide)]
  let w := walk ν n
  let g (x : Key P) := log (fiber w D x) - log (fiber w H x)
  let c (x : Key P) := (if ¬ Good D r n x then (1:ℝ) else 0) + g x
  have hg (x : Key P) (hx : 0 < w x) : 0 ≤ g x :=
    sub_nonneg.mpr (log_le_log (hx.trans_le (fiber_lower w H x)) (fiber_mono w hd x))
  have hc (x : Key P) (hx : 0 < w x) : 0 ≤ c x :=
    add_nonneg (by split <;> norm_num) (hg x hx)
  refine ⟨c,⟨hc,?_⟩,?_⟩
  · intro x y hx hy he hne
    by_cases h₁ : Good D r n x
    · by_cases h₂ : Good D r n y
      · obtain ⟨hp,hq⟩ := hdet x y h₁ h₂ he (fun e => hne ⟨congrArg letter e.1,e.2⟩)
        simpa only [c,g,ite_eq_right (not_not.mpr h₁),ite_eq_right (not_not.mpr h₂),
          zero_add] using log_gain w hd hp hq hx hy
      have h₃ : 1 ≤ c y := by
        simp only [c,ite_eq_left h₂,le_add_iff_nonneg_right]
        exact hg y hy
      exact h₃.trans (le_add_of_nonneg_left (hc x hx))
    have h₃ : 1 ≤ c x := by
      simp only [c,ite_eq_left h₁,le_add_iff_nonneg_right]
      exact hg x hx
    exact h₃.trans (le_add_of_nonneg_right (hc y hy))
  have hc' : w.E c = w.prob (fun x => ¬ Good D r n x) + (tagH w H - tagH w D) := by
    unfold c g tagH
    rw [Law.E_add,Law.E_sub,Law.prob_E,neg_sub_neg]
    refine congrArg (· + _) (w.E_congr fun x _ => ?_)
    by_cases hx : Good D r n x <;> simp [hx]
  rw [hc']
  refine (add_le_add (h.typical hν hD' hn) (hh.2 D hD)).trans ?_
  linarith only [inv_mono h.hk (show 79 ≤ 400 by decide),
    scale_inv (a:=78) (b:=79) h.hk (show 2 ≤ K by linarith only [h.big]) (by decide)]

end Data
end LogRank.CharacterMonoid
