module
public import LogRank.ShortMoves.Main

/-! The disagreement formulation for isotropic labels. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Real Entropy

variable {P Q X Y ι : Type} [Fintype ι]
  {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]

private lemma flip_value (u v : Bool) (w : ℝ) :
    2 * LogRank.sign u * (if v ≠ u then w else 0) =
      w * (LogRank.sign u - LogRank.sign v) := by
  cases u <;> cases v <;> simp [LogRank.sign] <;> ring

/-- A vector identity suffices to balance the moves, with no spanning hypothesis. -/
theorem balanced_of_vectors (f : P → Q → Bool) (a : X → P) (m : ∀ x, I x → P)
    (s : P → ι → ℝ) (t : Q → ι → ℝ) (L : ℝ)
    (he : ∀ p q, LogRank.sign (f p q) = L * (s p ⬝ᵥ t q))
    (h : ∀ x, ∃ w : I x → ℝ, (∀ i, 0 < w i) ∧
      (∑ i, w i • (s (a x) - s (m x i))) = (2:ℝ) • s (a x)) :
    Balanced f a m := by
  intro x
  obtain ⟨w,hp,hw⟩ := h x
  refine ⟨w,hp,fun y => ?_⟩
  have hh := congrArg (fun v => L*(v ⬝ᵥ t y)) hw
  simp only [sum_dotProduct,smul_dotProduct,sub_dotProduct,smul_eq_mul] at hh
  have h₀ : 2 * LogRank.sign (f (a x) y) ≠ 0 := by
    cases h' : f (a x) y <;> norm_num [LogRank.sign]
  apply mul_left_cancel₀ h₀
  rw [mul_sum,mul_one]
  simp_rw [flip_value,he]
  calc
    _ = L * ∑ i, w i * (s (a x) ⬝ᵥ t y - s (m x i) ⬝ᵥ t y) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := hh.trans (by ring)

variable [Fintype P] [Fintype Q] {R : ℕ}

/-- Isotropy is expressed by all second moments instead of entries of a matrix. -/
def Isotropic (p : Law P) (s : P → ι → ℝ) (R : ℕ) : Prop :=
  ∀ v : ι → ℝ, (R:ℝ) * p.E (fun x => (v ⬝ᵥ s x)^2) = v ⬝ᵥ v

omit [Fintype P] in
theorem disagreement (f : P → Q → Bool) (s : P → ι → ℝ) (t : Q → ι → ℝ)
    (q : Law Q) (ht : Isotropic q t R)
    (he : ∀ x y, LogRank.sign (f x y) = √(R:ℝ) * (s x ⬝ᵥ t y)) (x x' : P) :
    (s x - s x') ⬝ᵥ (s x - s x') = 4*q.prob (fun y => f x y ≠ f x' y) := by
  rw [← ht,Law.prob_E,← Law.E_mul_left,← Law.E_mul_left]
  refine q.E_congr fun y _ => ?_
  rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R),← mul_pow,
    sub_dotProduct,mul_sub,← he,← he]
  cases h : f x y <;> cases h' : f x' y <;> norm_num [LogRank.sign]


variable [Fintype X] [Fintype Y]

theorem isotropic (f : P → Q → Bool) (a : X → P) (b : Y → Q)
    (m : ∀ x, I x → P) (n : ∀ y, J y → Q)
    (s : P → ι → ℝ) (t : Q → ι → ℝ) (p : Law P) (q : Law Q)
    (hr : 1 ≤ R) (hrk : (Matrix.of fun p q => LogRank.sign (f p q)).rank ≤ R)
    (hp : Isotropic p s R) (hq : Isotropic q t R)
    (he : ∀ x y, LogRank.sign (f x y) = √(R:ℝ) * (s x ⬝ᵥ t y))
    {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : ∀ x i, q.prob (fun y => f (a x) y ≠ f (m x i) y) ≤ A)
    (ht : ∀ y j, p.prob (fun x => f x (b y) ≠ f x (n y j)) ≤ B)
    (hx : Antichain f a m) (hy : Antichain (flip f) b n) :
    ∃ d : ℕ, Protocol (fun x y => f (a x) (b y)) d ∧
      (d : ℝ) ≤ 10^20 * (1 + √(R:ℝ)*√A*√B) * (1 + log (2*(R:ℝ)))^3 := by
  have hp₀ : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  refine antichains f a b m n s t _ _ _ R hr hrk (by positivity)
    (by positivity) (by positivity) he ?_ ?_ hx hy
  · intro x i
    rw [disagreement f s t q hq he, Real.sq_sqrt ha.le]
    exact mul_le_mul_of_nonneg_left (hs x i) (by norm_num)
  intro y j
  have he' (x y) : LogRank.sign (flip f x y) = √(R:ℝ)*(t x ⬝ᵥ s y) :=
    (he y x).trans (congrArg _ (dotProduct_comm _ _))
  rw [disagreement (flip f) t s p hp he', Real.sq_sqrt hb.le]
  exact mul_le_mul_of_nonneg_left (ht y j) (by norm_num)

theorem one_sixth (f : P → Q → Bool) (a : X → P) (b : Y → Q)
    (m : ∀ x, I x → P) (n : ∀ y, J y → Q)
    (s : P → ι → ℝ) (t : Q → ι → ℝ) (p : Law P) (q : Law Q)
    (hr : 1 ≤ R) (hrk : (Matrix.of fun p q => LogRank.sign (f p q)).rank ≤ R)
    (hp : Isotropic p s R) (hq : Isotropic q t R)
    (he : ∀ x y, LogRank.sign (f x y) = √(R:ℝ) * (s x ⬝ᵥ t y))
    (hs : ∀ x i, q.prob (fun y => f (a x) y ≠ f (m x i) y) ≤ (R:ℝ)^(-1/3:ℝ))
    (ht : ∀ y j, p.prob (fun x => f x (b y) ≠ f x (n y j)) ≤ (R:ℝ)^(-1/3:ℝ))
    (hx : Antichain f a m) (hy : Antichain (flip f) b n) :
    ∃ d : ℕ, Protocol (fun x y => f (a x) (b y)) d ∧
      (d : ℝ) ≤ 2*10^20 * (R:ℝ)^(1/6:ℝ) * (1 + log (2*(R:ℝ)))^3 := by
  have hp₀ : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hA : 0 < (R:ℝ)^(-1/3:ℝ) := by positivity
  obtain ⟨d,hd,hc⟩ := isotropic f a b m n s t p q hr hrk hp hq he hA hA hs ht hx hy
  rw [mul_assoc (√(R:ℝ)),← sq _,Real.sq_sqrt hA.le,sqrt_eq_rpow,← rpow_add hp₀,
      show (1:ℝ)/2 + -1/3 = 1/6 by norm_num] at hc
  have h₀ := one_le_rpow (Nat.one_le_cast (α := ℝ) |>.mpr hr) (by norm_num : (0:ℝ) ≤ 1/6)
  have h₁ : 0 ≤ 1+log (2*(R:ℝ)) := le_trans zero_le_one (ell_one hr)
  exact ⟨d,hd,hc.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

end LogRank.ShortMoves
