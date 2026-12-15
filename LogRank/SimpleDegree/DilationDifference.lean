module
public import LogRank.SimpleDegree.DilationCentral
public import LogRank.DifferenceSpec

/-! A full family of torus dilations gives a one-class difference set. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {G S F : Type} [Group G] [Group S] [Field F]


theorem difference_size {m q s : ℕ} (hm : m ≤ 125000) (hq : 2 ≤ q)
    (hs : 0 < s) (hsm : s ≤ q^m) :
    log (s:ℝ) ≤ 250000 * log (q:ℝ)^2 := by
  refine (log_le_log (by positivity) (Nat.cast_le.mpr hsm)).trans ?_
  rw [Nat.cast_pow,log_pow]
  have hl := half_log hq
  have hm' : (m:ℝ) ≤ 125000 := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_right hm' (log_natCast_nonneg q)).trans ?_
  nlinarith

variable [Finite F]

/-- All differences of distinct root elements are conjugate to the
unit root. Detection of this one element suffices for injectivity. -/
theorem dilation_difference_indexed (u : F → G) (hadd : ∀ x y, u (x + y) = u x * u y)
    (a : Fˣ → F) (ha : Function.Injective a) (g : Fˣ → G)
    (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (p : G →* S) (hz : p (u 1) ≠ 1)
    (hc : log (Nat.card S:ℝ) ≤ 250000 * log (Nat.card F:ℝ)^2) :
    FewDifferences S := by
  let _ := Fintype.ofFinite F
  let v : F → S := p ∘ u
  have h (x y : F) : v (x + y) = v x * v y := by simp [v,hadd]
  have hv : v 1 ≠ 1 := hz
  have h₀ : v 0 = 1 := by
    have h' := h 0 0
    rw [zero_add] at h'
    exact mul_eq_left.mp h'.symm
  have he (i : Fˣ) : p (g i) * v (a i) * (p (g i))⁻¹ = v 1 := by
    have hm := hg i 1
    rw [mul_one] at hm
    change p (g i) * p (u (a i)) * (p (g i))⁻¹ = p (u 1)
    rw [← map_mul,← hm,map_mul,mul_inv_cancel_right]
  have hne (i : Fˣ) : a i ≠ 0 := by
    intro h'
    apply hv
    rw [← he,h',h₀,mul_one,mul_inv_cancel]
  let f (i : Fˣ) := Units.mk0 (a i) (hne i)
  have hfi : Function.Injective f := fun i j h' => ha (congrArg Units.val h')
  have hcj (x : F) (hx : x ≠ 0) : IsConj (v x) (v 1) := by
    obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp hfi) (Units.mk0 x hx)
    have hi' : a i = x := congrArg Units.val hi
    exact isConj_iff.mpr ⟨p (g i),hi' ▸ he i⟩
  have hd (x y : F) : (v x)⁻¹ * v y = v (y-x) := by
    rw [inv_mul_eq_iff_eq_mul,← h,add_sub_cancel]
  have hinj : Function.Injective v := by
    intro x y hxy
    by_contra h'
    change x ≠ y at h'
    obtain ⟨c,he⟩ := isConj_iff.mp (hcj (y-x) (sub_ne_zero.mpr h'.symm))
    rw [← hd,hxy,inv_mul_cancel,mul_one,mul_inv_cancel] at he
    exact hv he.symm
  refine ⟨univ.image v,{v 1},univ_nonempty.image v,singleton_nonempty _,⟨?_,?_⟩,?_⟩
  · simpa using hv.symm
  · intro x hx y hy hxy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    have h' : x ≠ y := fun he => hxy (congrArg v he)
    exact ⟨v 1,mem_singleton_self _, (hd x y).symm ▸ hcj (y-x) (sub_ne_zero.mpr h'.symm)⟩
  simpa [card_image_of_injective _ hinj, Nat.card_eq_fintype_card (α := F)] using hc

theorem dilation_differences [Finite S] {m : ℕ}
    (u : F → G) (hadd : ∀ x y, u (x + y) = u x * u y)
    (a : Fˣ → F) (ha : Function.Injective a) (g : Fˣ → G)
    (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (p : G →* S) (hz : p (u 1) ≠ 1)
    (hs : Nat.card S ≤ Nat.card F^m) (hm : m ≤ 125000) :
    FewDifferences S := by
  let _ := Fintype.ofFinite F
  have hq : 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  exact dilation_difference_indexed u hadd a ha g hg p hz
    (difference_size hm hq Nat.card_pos hs)

end LogRank.SimpleDegree
