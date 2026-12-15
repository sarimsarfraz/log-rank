module
public import LogRank.TangentSpan.Capacity

/-! Inductive bounds and dimension checks for the auxiliary fields on a trial. -/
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

/-- Inductive information kept at every prefix of the trial sequence. -/
structure Control (p : Plan) (K : ℝ) (D l : ℕ) (P : Mat (V × V)) (μ : Law X)
    (F : X → Matrix (Mono W p.n) V ℝ) : Prop where
  span : ∀ j, j ≤ p.n → Width μ (fun x => coords (grade j (F x))) (cap p K D l j)
  coeff : ∀ j, j ≤ p.n → ∀ x, 0 < μ x → fnorm (grade j (F x))^2 ≤ p.a l j
  square : ∀ k, k ≤ 2*p.n → ∀ x, 0 < μ x → fnorm (grade k (bad P (F x)))^2 ≤ p.b l k

namespace Control
variable (h : Control p K D l P μ F)
include h

lemma shift (hs : Shift μ ν c) : Control p K D l P ν F :=
  ⟨fun j hj => (h.span j hj).shift hs,fun j hj x hx => h.coeff j hj x (hs.support hx),
    fun k hk x hx => h.square k hk x (hs.support hx)⟩

lemma bound_a (hj : j ≤ p.n) :
    Bdd μ (fun x => coords (grade j (F x))) (√(p.a l j)) := by
  intro x hx
  rw [coords_norm]
  exact le_sqrt_of_sq_le (h.coeff j hj x hx)

lemma bound_b (hk : k ≤ 2*p.n) :
    Bdd μ (fun x => coords (grade k (bad P (F x)))) (√(p.b l k)) := by
  intro x hx
  rw [coords_norm]
  exact le_sqrt_of_sq_le (h.square k hk x hx)

variable (q : Checks p K C₀ C D L₀ L B H J')
include q

lemma norm (hl : l ≤ p.N*p.T) (x : X) (hx : 0 < μ x) : fnorm (F x) ≤ p.H := by
  refine (grade_total _).trans ((sum_le_sum ?_).trans (q.a_sum hl))
  exact fun i _ => le_sqrt_of_sq_le (h.coeff i.val (by omega) x hx)

lemma norm_bad (hl : l ≤ p.N*p.T) (x : X) (hx : 0 < μ x) :
    fnorm (bad P (F x)) ≤ p.ζ := by
  have he := q.b_sum hl
  rw [two_mul] at he
  refine (grade_total _).trans ((sum_le_sum ?_).trans he)
  exact fun i _ => le_sqrt_of_sq_le (h.square i.val (by omega) x hx)

lemma bounded (hl : l ≤ p.N*p.T) : Bdd μ (fun x => coords (F x)) p.H := by
  intro x hx
  rw [coords_norm]
  exact h.norm q hl x hx

lemma top (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) (x : X) (hx : 0 < μ x) :
    grade p.n (F x) = 0 := by
  have ht := (h.span p.n le_rfl).vanish ((cap_le q hk hl _).trans_lt q.terminal) x hx
  exact congrArg asMat ht

lemma width (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) :
    Width μ (fun x => coords (F x)) (total p K D) := by
  have hw (i : Fin (p.n+1)) : Width μ (fun x => coords (grade i.val (F x))) (K^(D+1)) :=
    (h.span i.val (by omega)).mono ((cap_le q hk hl i.val).trans (limit_le hk D i.val))
  have ht := Width.sum (fun i : Fin (p.n+1) => fun x => coords (grade i.val (F x)))
    (fun _ => K^(D+1)) hw
  have he : (∑ _i : Fin (p.n+1), K^(D+1)) = total p K D := by simp [total]
  rw [he] at ht
  apply ht.congr
  intro x _
  funext i
  simpa only [coords,Finset.sum_apply,Matrix.sum_apply] using
    congrArg (fun M => M i.1 i.2) (grade_all (F x)).symm

lemma width_bad (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) (k : ℕ) :
    Width μ (fun x => coords (grade k (bad P (F x)))) (K^p.D₀) := by
  have hw := h.width q hk hl
  have ht := (hw.tensor hw).map (mix W p.n P)
  have hj := ht.map (cut Mono.deg k ⊗ₖ (1 : Mat (V × V)))
  apply (hj.mono ((sq _).symm.le.trans (total_sq q hk))).congr
  intro x _
  simp only [mix_apply,coords_mul,transpose_one,Matrix.mul_one,TangentFock.grade,TangentFock.slice,bad,sqCoeffs]

end Control

end LogRank.TangentSpan
