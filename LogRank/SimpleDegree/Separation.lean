module
public import LogRank.SimpleDegree.Dilation
public import LogRank.Separation.Indexed

/-! A finite-field dilation test for the group-theoretic separation criterion. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {G S F I : Type} [Group G] [Group S] [Field F]


theorem separation_size {m q d s : ℕ} (hm : m ≤ 250000)
    (hd : 1 ≤ d) (hq : q - 1 ≤ 2*d) (hs : 0 < s) (hsm : s ≤ q^m) :
    log (s:ℝ) ≤ 10^6 * log (2*(d:ℝ))^2 := by
  have h₀ : 1/2 ≤ log (2*(d:ℝ)) := by
    simpa using (half_log (a := 2*d) (by omega))
  have h : (s:ℝ) ≤ ((2*(d:ℝ))^2)^m := by
    have hq' : q ≤ (2*d)^2 := by nlinarith [show q ≤ 2*d+1 by omega]
    exact_mod_cast (hsm.trans (Nat.pow_le_pow_left hq' m))
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_pow,log_pow,Nat.cast_two]
  have hl : log (2*(d:ℝ)) ≤ 2 * log (2*(d:ℝ))^2 := by nlinarith
  have hm' : (m:ℝ) ≤ 250000 := by exact_mod_cast hm
  nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hm' (sq_nonneg (log (2*(d:ℝ))))]

variable [Finite I] [Nonempty I]

theorem dilation_indexed (u : F → G) (hadd : ∀ x y, u (x + y) = u x * u y)
    (a : I → F) (ha : Function.Injective a) (g : I → G)
    (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (p : G →* S) (hz : p (u 1) ≠ 1)
    (hc : log (Nat.card S:ℝ) ≤ 10^6 * log (2*(Nat.card I:ℝ))^2) :
    ManySeparated S := by
  let v : F → S := p ∘ u
  have h (x y : F) : v (x + y) = v x * v y := by simp [v,hadd]
  let H := Subgroup.closure (Set.range v)
  have hx (x : F) : v x ∈ H := Subgroup.subset_closure (Set.mem_range_self x)
  have : IsMulCommutative H := by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    change v x * v y = v y * v x
    rw [← h,← h,add_comm]
  refine Separation.indexed H _ (hx 1) hz (p ∘ g) ?_ hc
  intro i j hij
  let t := (a j - a i)⁻¹
  have ht : a j * t = a i * t + 1 := by
    have he : (a j - a i) * t = 1 :=
      mul_inv_cancel₀ (sub_ne_zero.mpr (ha.ne hij.symm))
    rwa [sub_mul,sub_eq_iff_eq_add,add_comm] at he
  exact ⟨v t,v (a i*t),hx _,by simp [v,← map_mul,hg],
    by simp [v,← map_mul,hg,ht,hadd]⟩

variable [Finite S]

/-- At least half the nonzero scalings suffice for groups of order
at most q^250000. Only one root element needs to survive. -/
theorem dilation_separation {m : ℕ}
    (u : F → G) (hadd : ∀ x y, u (x + y) = u x * u y)
    (a : I → F) (ha : Function.Injective a) (g : I → G)
    (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (p : G →* S) (hz : p (u 1) ≠ 1)
    (hq : Nat.card F - 1 ≤ 2 * Nat.card I)
    (hs : Nat.card S ≤ Nat.card F^m) (hm : m ≤ 250000) :
    ManySeparated S := by
  exact dilation_indexed u hadd a ha g hg p hz
    (separation_size hm Nat.card_pos hq Nat.card_pos hs)

end LogRank.SimpleDegree
