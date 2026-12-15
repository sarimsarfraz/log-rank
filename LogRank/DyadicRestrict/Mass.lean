module
public import LogRank.DyadicRestrict.Spec

/-!
# A dyadic denominator bound by halving the frequencies that agree at a point
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

private lemma halve (hG : ∀ x : G, x+x = 0) (S : Finset (AddChar G ℂ))
    (s : AddChar G ℂ) (hs : s ∈ S) :
    ∃ x : G, 2 * (S.filter (fun q => q x = s x)).card ≤ S.card + 1 := by
  have h (x : G) : 2 * ((S.filter (fun q => q x = s x)).card : ℝ) =
      ∑ q ∈ S, (1 + (q x * conj (s x)).re) := by
    rw [show 2 * ((S.filter (fun q => q x = s x)).card : ℝ) =
        ∑ _q ∈ S.filter (fun q => q x = s x), (2:ℝ) by simp [mul_comm], sum_filter]
    refine sum_congr rfl fun q _ => ?_
    rcases binary_char hG s x with h₁|h₁ <;>
      rcases binary_char hG q x with h₂|h₂ <;> norm_num [h₁,h₂]
  have ht : (∑ x : G, 2 * ((S.filter (fun q => q x = s x)).card : ℝ)) =
      ∑ _x : G, ((S.card:ℝ) + 1) := by
    simp_rw [h]
    rw [sum_comm]
    simp_rw [sum_add_distrib, ← Complex.re_sum, char_orthogonal]
    simp [hs]
    ring
  obtain ⟨x,_,hx⟩ := Finset.exists_le_of_sum_le univ_nonempty ht.le
  exact ⟨x,by exact_mod_cast hx⟩

omit [Fintype G] in
private lemma integral_projection (hG : ∀ x : G, x+x = 0) (S : Finset (AddChar G ℂ))
    (c : AddChar G ℂ → ℂ) (hc : ∀ y, ∃ n : ℤ, (∑ q ∈ S, c q * q y) = n)
    (s : AddChar G ℂ) (x y : G) :
    ∃ n : ℤ, (∑ q ∈ S.filter (fun q => q x = s x), 2 * c q * q y) = n := by
  obtain ⟨n,hn⟩ := hc y
  obtain ⟨m,hm⟩ := hc (x+y)
  have h : (∑ q ∈ S.filter (fun q => q x = s x), 2 * c q * q y) =
      n + s x * m := by
    rw [← hn, ← hm, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [AddChar.map_add_eq_mul]
    rcases binary_char hG s x with h₁|h₁ <;>
      rcases binary_char hG q x with h₂|h₂ <;> norm_num [h₁,h₂] <;> ring
  rw [h]
  rcases binary_char hG s x with h₁|h₁
  · exact ⟨n + m, by simp [h₁]⟩
  · exact ⟨n - m, by simp [h₁, sub_eq_add_neg]⟩

private lemma granularity (hG : ∀ x : G, x+x = 0) {t : ℕ} (S : Finset (AddChar G ℂ))
    (c : AddChar G ℂ → ℂ) (hc : ∀ y, ∃ n : ℤ, (∑ q ∈ S, c q * q y) = n)
    (s : AddChar G ℂ) (hs : s ∈ S) (ht : S.card ≤ 2^t) :
    ∃ n : ℤ, (2:ℂ)^t * c s = n := by
  induction t generalizing S c with
  | zero =>
    obtain ⟨a,rfl⟩ := card_eq_one.mp (le_antisymm (by simpa using ht) (card_pos.mpr ⟨s,hs⟩))
    simpa [mem_singleton.mp hs] using hc 0
  | succ t ih =>
    obtain ⟨x,hx⟩ := halve hG S s hs
    rw [pow_succ] at ht
    have hh : (S.filter (fun q => q x = s x)).card ≤ 2^t := by omega
    obtain ⟨n,hn⟩ := ih _ (fun q => 2 * c q) (integral_projection hG S c hc s x)
      (mem_filter.mpr ⟨hs,rfl⟩) hh
    exact ⟨n, by rw [pow_succ,mul_assoc]; exact hn⟩


theorem coeff_integer (hG : ∀ x : G, x+x = 0) {f : G → Bool} {t : ℕ}
    (ht : sparsity f ≤ 2^t) (s : AddChar G ℂ) :
    ∃ n : ℤ, (2:ℂ)^t * coeff f s = n := by
  by_cases hs : s ∈ support f
  · refine granularity hG (support f) (coeff f) ?_ s hs ht
    intro y
    rw [← fourier_inversion]
    exact ⟨if f y then 1 else -1, by cases f y <;> simp [sign]⟩
  · exact ⟨0, by simp [not_ne_iff.mp (mt mem_support.mpr hs)]⟩

theorem coeff_floor (hG : ∀ x : G, x+x = 0) {f : G → Bool} {r : ℕ}
    (hr : sparsity f ≤ r) {s : AddChar G ℂ} (hs : s ∈ support f) :
    1 / (2 * (r:ℝ)) ≤ ‖coeff f s‖ := by
  have hrp : 0 < r := (sparsity_pos f).trans_le hr
  let t := (Nat.log 2 r).succ
  have h₁ : r ≤ 2^t := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  have h₂ : 2^t ≤ 2*r := by
    dsimp [t]
    rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    exact Nat.pow_log_le_self _ hrp.ne'
  obtain ⟨n,hn⟩ := coeff_integer hG (hr.trans h₁) s
  have hn' : n ≠ 0 := by
    intro hz
    have h0 := mul_ne_zero (show (2:ℂ)^t ≠ 0 from pow_ne_zero _ (by norm_num)) (mem_support.mp hs)
    exact h0 (by simpa [hz] using hn)
  have hu := congrArg norm hn
  rw [norm_mul,norm_pow,Complex.norm_intCast] at hu
  norm_num at hu
  rw [div_le_iff₀ (by positivity),mul_comm ‖coeff f s‖]
  calc
    _ ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn'
    _ = (2:ℝ)^t * ‖coeff f s‖ := hu.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (norm_nonneg _)

theorem spectrum_floor (hG : ∀ x : G, x+x = 0) {f : G → Bool} {r : ℕ}
    (hr : sparsity f ≤ r) (a : freq f) (ha : 0 < spectrum f a) :
    1 / (2 * (r:ℝ))^2 ≤ spectrum f a := by
  have hh := pow_le_pow_left₀ (by positivity) (coeff_floor hG hr ((spectrum_pos_iff f a).mp ha)) 2
  simpa only [spectrum_apply,div_pow,one_pow] using hh

theorem walsh_eq (hG : ∀ x : G, x+x = 0) (f : G → Bool) (a : freq f) :
    (walsh f a : ℂ) = coeff f a.val := by
  apply Complex.conj_eq_iff_re.mp
  have hs (x : G) : conj (a.val x) = a.val x := by
    rcases binary_char hG a.val x with h|h <;> simp [h]
  simp [coeff, hs]

theorem walsh_sq (hG : ∀ x : G, x+x = 0) (f : G → Bool) (a : freq f) :
    walsh f a ^ 2 = spectrum f a := by
  rw [spectrum_apply, ← walsh_eq hG, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end LogRank.Dyadic
