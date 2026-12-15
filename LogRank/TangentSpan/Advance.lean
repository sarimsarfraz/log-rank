module
public import LogRank.TangentSpan.Control
public import LogRank.TangentBudget.Step

/-! Dimension and energy recurrences for one trial, with no enlargement of the prior error. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSpan
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

variable {F : X → Matrix (Mono W p.n) V ℝ} {P : Mat (V × V)}

variable {R : X → Matrix (U × Mono W p.n) V ℝ} {m : ℕ}

open TangentAlgebra

/-- The part of the product error independent of the previous bound at each degree. -/
def fee (p : Plan) (m : ℕ) : ℝ :=
  productBound p.n * (p.G * (m:ℝ)^(-0.225:ℝ) * p.H^2 + 2*p.H*(((p.n:ℝ)+1)*p.ε₁))

/-- Data sufficient for one deterministic update. -/
structure Update (p : Plan) (K : ℝ) (D l m : ℕ) (P : Mat (V × V)) (μ : Law X)
    (F : X → Matrix (Mono W p.n) V ℝ) (R : X → Matrix (U × Mono W p.n) V ℝ) : Prop where
  space : ∀ j, j < p.n → Width μ (fun x => coords (part j (R x))) (quota p K D (j+1))
  short : ∀ x, 0 < μ x → Short (R x)
  size : ∀ j, j ≤ p.n → ∀ x, 0 < μ x → fnorm (part j (R x)) ≤ p.G * √(p.a l j)
  linear : ∀ k, k ≤ 2*p.n → ∀ x, 0 < μ x →
    fnorm (part k (firstOrder P (F x) (R x))) ≤ p.G * √(p.b l k) + fee p m

omit [Fintype I] in
lemma Width.rows (A : Matrix I J ℝ) {Z : X → Matrix J V ℝ}
    (h : Width μ (fun x => coords (Z x)) r) : Width μ (fun x => coords (A * Z x)) r := by
  apply (h.map (A ⊗ₖ (1 : Mat V))).congr
  intro x _
  simp only [coords_mul,transpose_one,Matrix.mul_one]

namespace Update
variable (u : Update p K D l m P μ F R) (h : Control p K D l P μ F)
include u

lemma total_norm (q : Checks p K C₀ C D L₀ L B H J') (hl : l ≤ p.N*p.T)
    (x : X) (hx : 0 < μ x) : fnorm (R x) ≤ p.G*p.H := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.a_sum hl) q.G_pos.le)
  rw [Finset.mul_sum]
  have he := fnorm_total (fun j : Fin (p.n+1) => part j.val (R x))
  rw [part_all] at he
  exact he.trans (sum_le_sum fun j _ => u.size j.val (by omega) x hx)

include h

lemma dim (hj : j ≤ p.n) :
    Width μ (fun x => coords (grade j (step p.s (F x) (R x)))) (cap p K D (l+1) j) := by
  cases j with
  | zero =>
    simp only [step_bottom,cap,ite_true]
    apply Width.rows
    simpa only [cap,ite_true] using h.span 0 hj
  | succ j =>
    simp only [step_succ]
    unfold step
    rw [← cap_add]
    have ho := Width.rows (old W U p.n) (h.span (j+1) hj)
    have hn := Width.rows (put W U p.n) (u.space j hj)
    exact ho.add (hn.scale (√p.s))

variable (q : Checks p K C₀ C D L₀ L B H J')
include q

lemma coefficient (hj : j ≤ p.n) (x : X) (hx : 0 < μ x) :
    fnorm (grade j (step p.s (F x) (R x))) ^ 2 ≤ p.a (l+1) j := by
  refine (grade_energy q.s_pos.le _ _ _).trans ?_
  have hc := h.coeff j hj x hx
  cases j with
  | zero => simpa only [incoming_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
      Checks.a_bottom] using hc
  | succ j =>
    rw [incoming_succ]
    have ht := pow_le_pow_left₀ (fnorm_nn _) (u.size j (by omega) x hx) 2
    rw [mul_pow,sq_sqrt (q.a_nonneg _ _)] at ht
    exact (add_le_add hc (mul_le_mul_of_nonneg_left ht q.s_pos.le)).trans
      (by rw [← mul_assoc]; exact q.a_step _ _)

lemma square (hl : l ≤ p.N*p.T) (hm : p.possible B m) (hp : Small P)
    (hk : k ≤ 2*p.n) (x : X) (hx : 0 < μ x) :
    fnorm (grade k (bad P (step p.s (F x) (R x)))) ^ 2 ≤ p.b (l+1) k := by
  refine (projected_energy hp q.s_pos.le _ (u.short x hx) k).trans ?_
  rw [add_assoc]
  have hc := h.square k hk x hx
  have ht := u.total_norm q hl x hx
  cases k with
  | zero =>
    have h₀ : 0 ≤ fee p m := by
      unfold fee productBound
      have := q.ε₁_pos
      have := q.G_pos
      have := q.H_pos
      have := q.m₀_pos.trans hm.1
      positivity
    have he := q.remainder hm (le_refl (0:ℝ))
      (fnorm_nn (incoming 0 (firstOrder P (F x) (R x)))) (fnorm_nn _) (by
        rw [incoming_zero,sqrt_zero,mul_zero,zero_add]
        exact h₀) ht
    rw [mul_zero,zero_add] at he
    exact (add_le_add hc he).trans_eq (Checks.b_bottom _ _)
  | succ k =>
    rw [incoming_succ]
    have he := q.remainder hm (q.b_nonneg l k) (fnorm_nn _) (fnorm_nn _)
      (u.linear k (by omega) x hx) ht
    exact (add_le_add hc he).trans (by rw [← add_assoc]; exact q.b_step _ _)

theorem advance (hl : l ≤ p.N*p.T) (hm : p.possible B m) (hp : Small P) :
    Control p K D (l+1) P μ (fun x => step p.s (F x) (R x)) :=
  ⟨fun _ => u.dim h,fun _ => u.coefficient h q,fun _ => u.square h q hl hm hp⟩

end Update

end LogRank.TangentSpan
