module
public import LogRank.GroupEntropy.Kernels

/-!
# Finite heat kernels for the quantitative argument

The reference step η need not have full support. We use a positive step τ
controlling one η-shift with bounded entropy cost. All times are integers,
so convolution powers have an exact semigroup law. Sampling dyadic scales
and distinct times within each scale replaces a log-uniform integral.
-/

@[expose] public section
noncomputable section

namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {A : Type} [Fintype A] (p q : Law A)

theorem E_neg (f : A → ℝ) : p.E (fun x => -f x) = -p.E f := by simp [E]

theorem E_mul_right (f : A → ℝ) (c : ℝ) :
    p.E (fun x => f x * c) = p.E f * c := by
  simpa only [mul_comm c] using p.E_mul_left c f

theorem E_sum_finset {B : Type} (S : Finset B) (f : B → A → ℝ) :
    p.E (fun x => ∑ b ∈ S, f b x) = ∑ b ∈ S, p.E (f b) := by
  simp only [E,mul_sum]
  exact sum_comm

theorem abs_E_le (f : A → ℝ) : |p.E f| ≤ p.E (fun x => |f x|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (p.nn i)]

theorem sq_E_le (f : A → ℝ) : (p.E f)^2 ≤ p.E (fun x => (f x)^2) := by
  have h := p.E_nonneg (f := fun x => (f x)^2 - 2 * p.E f * f x + (p.E f)^2)
    (fun x => by nlinarith [sq_nonneg (f x - p.E f)])
  rw [E_add,E_sub,E_mul_left,E_const] at h
  linarith

theorem E_sqrt_le {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) :
    p.E (fun x => √(f x)) ≤ √(p.E f) := by
  apply le_sqrt_of_sq_le
  refine (p.sq_E_le (fun x => √(f x))).trans_eq ?_
  exact p.E_congr fun x _ => sq_sqrt (hf x)

theorem E_dom {c : ℝ} (hd : ∀ x, p x ≤ c * q x) {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) :
    p.E f ≤ c * q.E f := by
  unfold E
  rw [mul_sum]
  exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_right (hd x) (hf x)).trans_eq (mul_assoc _ _ _)

def uniform (B : Type) [Fintype B] [Nonempty B] : Law B where
  mass _ := 1 / Fintype.card B
  nn _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem uniform_E (B : Type) [Fintype B] [Nonempty B] (f : B → ℝ) :
    (uniform B).E f = (∑ x, f x) / Fintype.card B := by
  simp only [E,uniform,← mul_sum]
  ring

theorem uniform_apply (B : Type) [Fintype B] [Nonempty B] (x : B) :
    uniform B x = 1 / Fintype.card B := rfl

end Entropy.Law

namespace Heat
open Entropy Entropy.Law

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- One step of the smoothed random walk. The cost of every estimate
is uniform over the group, even if η is supported on a proper subgroup. -/
structure Kernel (η : Law G) where
  step : Law G
  pos : ∀ q, 0 < step q
  stay : 1/4 ≤ step 0
  dom : ∀ x, η x ≤ 8 * step x
  control : ∀ q, (η ⊛ step) q ≤ 2 * step q
  entropy : step.H ≤ η.H + 6

namespace Kernel

variable {η : Law G} (W : Kernel η)

/-- Time-t noise law. -/
def p (t : ℕ) : Law G := W.step.walk t

/-- Relative entropy of the translate by h against the time-t noise.
All estimates of this divergence use positive t. -/
def D (t : ℕ) (h : G) : ℝ :=
  (W.p t).E fun q => log (W.p t q) - log (W.p t (q+h))

@[simp] theorem p_one : W.p 1 = W.step := W.step.walk_one

theorem p_succ (t : ℕ) : W.p (t+1) = W.step ⊛ W.p t := W.step.walk_succ t

theorem p_add (t u : ℕ) : W.p (t+u) = W.p t ⊛ W.p u := W.step.walk_add t u

theorem p_pos {t : ℕ} (ht : 1 ≤ t) (q : G) : 0 < W.p t q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [p_add,p_one,conv_comm,conv_apply]
  obtain ⟨x,hx⟩ := (W.p n).exists_pos
  exact (W.p n).E_single_pos (fun _ => W.step.nn _) hx (W.pos _)

theorem p_control {t : ℕ} (ht : 1 ≤ t) (q : G) :
    (η ⊛ W.p t) q ≤ 2 * W.p t q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [p_add,p_one,conv_comm W.step,← conv_assoc,conv_comm η,conv_assoc,
    conv_apply,conv_apply,← E_mul_left]
  exact (W.p n).E_mono fun _ _ => W.control _

theorem H_le (t : ℕ) : (W.p t).H ≤ t * (η.H + 6) :=
  (W.step.H_walk_le t).trans (mul_le_mul_of_nonneg_left W.entropy (Nat.cast_nonneg _))

theorem D_nonneg {t : ℕ} (ht : 1 ≤ t) (h : G) : 0 ≤ W.D t h := by
  apply (W.p t).kl_nonneg _ (fun _ => (W.p t).nn _) (fun _ _ => W.p_pos ht _)
  simp_rw [add_comm _ h]
  rw [sum_shift,(W.p t).total]

@[simp] theorem D_zero (t : ℕ) : W.D t 0 = 0 := by simp [D]

end Kernel

/-- The integer times 2^j (A+i), with 0 ≤ j < L and 0 ≤ i < A. -/
structure Grid where
  A : ℕ
  L : ℕ
  hA : 0 < A
  hL : 0 < L

namespace Grid
variable (T : Grid)

abbrev Index := Fin T.L × Fin T.A

instance : Nonempty T.Index := ⟨⟨⟨0,T.hL⟩,⟨0,T.hA⟩⟩⟩

def time (u : T.Index) : ℕ := 2^u.1.val * (T.A + u.2.val)

def law : Law T.Index := uniform _

theorem size : Fintype.card T.Index = T.L * T.A := by simp [Index]

end Grid
end Heat
end LogRank
