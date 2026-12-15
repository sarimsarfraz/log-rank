module
public import LogRank.PowersEntropy.Tests.Joint

/-!
# Scalar concentration for a tensor test

Condition first on the first input. On each fiber the remaining
quadratic test is a positive contraction. The fiber mean is itself a
positive contraction tested on the first input. A union bound completes
the induction without independence assumptions between the deviations.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]

lemma tail_step (μ : Law X) (ν : Law Y) (g : X → Y → ℝ) {n δ B : ℝ}
    (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hu : μ.prob (fun x => μ.E (fun z => ν.E (g z)) + δ < ν.E (g x)) ≤ B)
    (hv : ∀ x, 0 < μ x → ν.prob (fun y => ν.E (g x) + n*δ < g x y) ≤ n*B) :
    μ.E (fun x => ν.prob (fun y =>
      μ.E (fun z => ν.E (g z)) + (n+1)*δ < g x y)) ≤ (n+1)*B := by
  rw [add_mul n 1 B,one_mul,add_comm (n*B)]
  refine le_trans ?_ (add_le_add hu (le_refl (n*B)))
  rw [Law.prob_E,← μ.E_const (n*B),← Law.E_add]
  apply μ.E_mono
  intro x hx
  split
  next =>
    exact (ν.prob_le_one _).trans (le_add_of_nonneg_right (mul_nonneg hn hB))
  next he =>
    rw [zero_add]
    refine le_trans (ν.prob_mono ?_) (hv x hx)
    intro y hy
    linarith only [he,hy]

lemma prob_cons (μ : Law X) {m : ℕ} (P : (Fin (m+1) → X) → Prop) :
    (μ.samples (Fin (m+1))).prob P =
      μ.E (fun x => (μ.samples (Fin m)).prob (fun y => P (Fin.cons x y))) := by
  rw [Law.prob_E,Law.E_samples_succ]
  exact μ.E_congr fun _ _ => (Law.prob_E _ _).symm

lemma union_estimate (μ : Law X) (P : Y → X → Prop) {B : ℝ}
    (h : ∀ j, μ.prob (P j) ≤ B) :
    μ.prob (fun x => ∃ j, P j x) ≤ Fintype.card Y * B := by
  have hs : ∑ j, μ.prob (P j) ≤ Fintype.card Y * B := by
    simpa only [sum_const,nsmul_eq_mul,card_univ] using
      sum_le_sum (s := univ) (fun j _ => h j)
  refine le_trans ?_ hs
  simp only [Law.prob_E]
  rw [← Law.E_sum]
  apply μ.E_mono
  intro x _
  have hn (j : Y) (_ : j ∈ univ) : (0:ℝ) ≤ if P j x then 1 else 0 := by split <;> norm_num
  split
  next he =>
    obtain ⟨j,hj⟩ := he
    simpa only [ite_eq_left hj] using single_le_sum hn (mem_univ j)
  exact sum_nonneg hn

namespace Ensemble
variable (e : Ensemble X ι) {C c K δ : ℝ}

theorem joint_tail (h : e.Cap C c K) (hC : 0 ≤ C) (hδ : 0 < δ) (m : ℕ)
    (F : Mat (Fin m → ι)) (hF : Contractive F) :
    (e.joint m).μ.prob (fun z => (e.joint m).μ.E ((e.joint m).test F) + m*δ <
      (e.joint m).test F z) ≤ (m:ℝ) * (C * exp (-c*K*δ^2)) := by
  induction m with
  | zero =>
    have he : (e.joint 0).test F = fun _ => F.trace :=
      funext (e.joint_zero F)
    simp [he,Law.prob]
  | succ m ih =>
    let g (x : X) (y : Fin m → X) := quad (peeled F) (pairVec (e.s x) ((e.joint m).s y))
    have hp : Contractive (peeled F) := hF.reindex (peel m ι)
    let G := average (e.joint m).μ (fun y => fixRight (peeled F) ((e.joint m).s y))
    have hG : Contractive G :=
      Contractive.of_average fun y hy => hp.fixRight ((e.joint m).unit y hy)
    have he : (fun x => (e.joint m).μ.E (g x)) = e.test G :=
      funext (e.right_average F)
    have hu : e.μ.prob (fun x => e.μ.E (fun z => (e.joint m).μ.E (g z)) + δ <
        (e.joint m).μ.E (g x)) ≤ C * exp (-c * K * δ^2) := by
      rw [he]
      simp_rw [show ∀ x, (e.joint m).μ.E (g x) = e.test G x from e.right_average F]
      exact h G hG δ hδ
    have hv (x : X) (hx : 0 < e.μ x) : (e.joint m).μ.prob
        (fun y => (e.joint m).μ.E (g x) + m*δ < g x y) ≤
          (m:ℝ) * (C * exp (-c * K * δ^2)) := by
      have hf : g x = (e.joint m).test (fixLeft (peeled F) (e.s x)) :=
        funext fun _ => (fixLeft_quad _ _ _).symm
      rw [hf]
      exact ih _ (hp.fixLeft (e.unit x hx))
    rw [e.E_joint_succ,Nat.cast_succ]
    change (e.μ.samples (Fin (m+1))).prob _ ≤ _
    rw [prob_cons]
    simp only [e.joint_succ]
    exact tail_step e.μ (e.joint m).μ g (Nat.cast_nonneg _)
      (mul_nonneg hC (exp_pos _).le) hu hv

end Ensemble
end LogRank.PowersEntropy
