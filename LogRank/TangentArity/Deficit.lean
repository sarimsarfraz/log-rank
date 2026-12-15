module
public import LogRank.TangentArity.Recurrence

/-! The entropy deficit of copies of a signal. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] {μ : Law X}
  (a : Signal μ ι)

def E (t : ℕ) : ℝ := t * a.H - (a.copies t).H

lemma E_zero : E a 0 = 0 := by
  change (↑(0:ℕ):ℝ) * a.H - a.ensemble.H 0 = 0
  rw [a.ensemble.H_zero,Nat.cast_zero,zero_mul,sub_self]

lemma E_one : E a 1 = 0 := by
  change (↑(1:ℕ):ℝ) * a.H - a.ensemble.H 1 = 0
  rw [a.ensemble.H_one,Nat.cast_one,one_mul]
  exact sub_self _

lemma H_succ (t : ℕ) : (a.prod (a.copies t)).H = (a.copies (t+1)).H := by
  apply Signal.H_pull _ _ (peel t ι)
  exact fun x i => (tensorVec_cons (fun _ => a.v x) i.1 i.2).symm

lemma E_increment (t : ℕ) : E a (t+1) - E a t = a.II (a.copies t) := by
  rw [E,E,Nat.cast_succ,Signal.II,H_succ]
  ring

lemma E_nonneg (t : ℕ) : 0 ≤ E a t := by
  induction t with
  | zero => exact (E_zero a).ge
  | succ t ih =>
    have hv := a.nonneg (a.copies t)
    rw [← E_increment] at hv
    exact ih.trans (sub_nonneg.mp hv)

lemma E_mono : Monotone (fun t => E a (t+1) - E a t) := by
  apply monotone_nat_of_le_succ
  intro t
  change ((↑(t+1:ℕ):ℝ)*a.H-a.ensemble.H (t+1)) -
    ((t:ℝ)*a.H-a.ensemble.H t) ≤
    ((↑(t+2:ℕ):ℝ)*a.H-a.ensemble.H (t+2)) -
    ((↑(t+1:ℕ):ℝ)*a.H-a.ensemble.H (t+1))
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith only [diminishing a.ensemble t]

theorem signal_failure {n A N : ℕ} {R : ℝ}
    (hn : 1 < n) (hl : 1000 ≤ log (n:ℝ))
    (hi : 1.3*log (n:ℝ) ≤ a.II (a.copies (n-1)))
    (hR : 32*R ≤ slope N)
    (hu : ∀ t : ℕ, t < (100*n)^(jump A ^ N) →
      a.II (a.copies t) ≤ R*log (((100*n)^(jump A ^ N) : ℕ):ℝ)) :
    ∃ k : ℕ, k < N ∧ ∃ j : ℕ, A ≤ j ∧ j < jump A ∧
      ∃ m : ℕ, 0 < m ∧ m < (100*n)^(jump A ^ k) ∧
        ¬Step (E a) ((100*n)^(j*jump A ^ k)) m (charge (100*n) (jump A ^ k) k) := by
  have h₁ : ∀ t : ℕ, n ≤ t → 1.3*log (n:ℝ) ≤ E a (t+1) - E a t := by
    rw [← E_increment] at hi
    exact fun t ht => hi.trans (E_mono a (by omega : n-1 ≤ t))
  simp_rw [← E_increment] at hu
  obtain ⟨k,hk,j,hj,hj',m,hm,hfail⟩ := failed_step hn hl (E_zero a) (E_nonneg a) h₁ hR hu
  refine ⟨k,hk,j,hj,hj',m,?_,hm,hfail⟩
  by_contra! hz
  have he : m = 0 := by omega
  subst m
  apply hfail
  simp only [Step,zero_add,one_mul,zero_mul,E_zero,E_one,sub_zero,sub_self,mul_zero,zero_sub]
  have hs := slope_one k
  have ht := log_pos (show (1:ℝ) < ((100*n:ℕ):ℝ) by exact_mod_cast (by omega : 1 < 100*n))
  apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply neg_nonpos.mpr
  unfold charge
  positivity

end LogRank.TangentArity

