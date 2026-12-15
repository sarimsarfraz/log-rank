module
public import LogRank.TangentRun.Complete
public import LogRank.ScaleBridge.Groups

/-! Removing the logarithm shift, and finite multiplication problems. -/
@[expose] public section
noncomputable section
namespace LogRank
open Matrix Real

/-- The unshifted bound also uses the real rank of the given encoding. -/
theorem tangent_large_rank :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
      let r := ((Matrix.of fun x y => g (f x y)).rank : ℝ)
      let B := exp (C * (log r)^(1-c))
      2 ≤ r → (∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ B) ∧ JointRectangle f B := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := tangent_bound
  refine ⟨C * 2^(1-c),c,by positivity,hc,hc',?_⟩
  intro X Y _ _ g hg f r B hr
  have hr' : 0 < r := by linarith only [hr]
  have hl : log (2+r) ≤ 2 * log r := by
    have hh : 2 + r ≤ r^2 := by nlinarith only [hr]
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) hh
  obtain ⟨n,hn,hn'⟩ := (h g hg f).1
  have he : (n:ℝ) ≤ B := by
    apply hn'.trans
    change exp (C * (log (2+r))^(1-c)) ≤ exp (C * 2^(1-c) * (log r)^(1-c))
    rw [mul_assoc,← Real.mul_rpow (by norm_num) (log_nonneg (by linarith only [hr]))]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rpow_le_rpow
      (log_nonneg (by linarith only [hr])) hl (sub_nonneg.mpr hc'.le)) hC.le)
  exact ⟨⟨n,hn,he⟩,hn.joint he⟩

theorem tangent_improvement {A ε : ℝ} (hA : 0 < A) (a : ℝ) (hε : 0 < ε) :
    ScaleAsymptotic.EventuallyBelow (fun r => ε * scaleRate A a r) :=
  TangentAudit.improvement tangent_bound hA a hε

/-- Includes noncommutative groups with unrestricted representation degrees. -/
theorem tangent_groups :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ (G : Type) [Group G] [Fintype G] (f : G → Bool),
        let B := tangentRate C c (productMatrix f).rank
        (∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧ (n:ℝ) ≤ B) ∧
          JointRectangle (fun x y => f (x*y)) B := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := tangent_bound
  exact ⟨C,c,hC,hc,hc',fun _ _ _ f => h LogRank.sign sign_injective (fun x y => f (x*y))⟩

/-- Finite restrictions use their own rank. The ambient semigroup
can be infinite and the private input maps can repeat values. -/
theorem tangent_products :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ (G X Y : Type) [Mul G] [Fintype X] [Fintype Y]
        (a : X → G) (b : Y → G) (f : G → Bool),
        let F := fun x y => f (a x * b y)
        let B := tangentRate C c (Matrix.of fun x y => LogRank.sign (F x y)).rank
        (∃ n : ℕ, Protocol F n ∧ (n:ℝ) ≤ B) ∧ JointRectangle F B := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := tangent_bound
  exact ⟨C,c,hC,hc,hc',fun _ _ _ _ _ _ a b f =>
    h LogRank.sign sign_injective (fun x y => f (a x*b y))⟩

end LogRank
