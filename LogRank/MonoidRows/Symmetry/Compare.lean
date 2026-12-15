module
public import LogRank.MonoidRows.Symmetry.Tails

/-!
# Integrating the posterior comparison

A duplicate already supplies both the fresh input and an appropriate
complement of the output. Its input law is tilted by the forward
posterior. Integrating the deterministic comparison cancels exactly
that tilt, so a separate auxiliary posterior draw is unnecessary.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows.Symmetry
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  (η : Law G) (i j : I) {K L : ℝ} {d D : ℕ}

def comparison (K L : ℝ) (t : Pair I G) (z : G) : Prop :=
  exp (-L) ≤ weakMass η i j t ∧ F η (Fintype.card I) (rest t.2 j) (t.1 i) < K ^ (-(1/50:ℝ)) ∧
    (exp (-L) * exp (-(10*L))) * p η (Fintype.card I) (rest t.1 i + z) (t.2 j) ≤
      8 * p η (Fintype.card I) (rest t.2 j + z) (t.1 i)

lemma comparison_one (h : Scale d D (Fintype.card I) K L) {t : Pair I G}
    (ht : 0 < draw η I t) :
    (replica η i j t).prob (fun s => comparison η i j K L t (s.1 i)) ≤ exp (-L/2) := by
  let B := exp (-L)
  let C := exp (-L) * exp (-(10*L))
  let P := comparison η i j K L t
  let u := rest t.1 i
  let v := rest t.2 j
  let a := t.2 j
  let x := t.1 i
  let n := Fintype.card I
  have hB : 0 < B := exp_pos _
  have hC : 0 < C := by unfold C; positivity
  by_cases hh : ∃ z, P z
  · obtain ⟨_,he⟩ := hh
    have hprice : 8 * K ^ (-(1/50:ℝ)) ≤ C * (B * exp (-L/2)) := by
      refine (mul_le_mul_of_nonneg_left h.weak_scale (by norm_num : (0:ℝ) ≤ 8)).trans ?_
      unfold C B
      rw [← exp_add,← exp_add,← exp_add]
      exact absorb_exp (by linarith only [h.L1])
    apply le_of_mul_le_mul_left _ hB
    apply le_of_mul_le_mul_left _ hC
    calc
      _ ≤ C * (weakMass η i j t * (replica η i j t).prob (fun s => P (s.1 i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he.1 (Law.prob_nn _ _)) hC.le
      _ ≤ 8 * F η n v x := by
        rw [replica_probability η i j ht P,F,← E_mul_left,← E_mul_left]
        refine η.E_mono fun z _ => ?_
        by_cases hz : P z
        · rw [ite_eq_left hz,mul_one]
          exact hz.2.2
        rw [ite_eq_right hz,mul_zero,mul_zero]
        exact mul_nonneg (by norm_num) (p_nn η _ _ _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left he.2.1.le (by norm_num : (0:ℝ) ≤ 8)).trans hprice
  push Not at hh
  change (replica η i j t).prob (fun s => P (s.1 i)) ≤ _
  simp only [prob,hh,ite_false,sum_const_zero]
  exact (exp_pos _).le

lemma comparison_prob (h : Scale d D (Fintype.card I) K L) :
    (twins η i j).prob (fun w => comparison η i j K L w.1 (w.2.1 i)) ≤ exp (-L/2) := by
  rw [twin_expect η i j (fun t s => comparison η i j K L t (s.1 i))]
  exact (draw η I).E_le_of_forall_le fun _ ht => comparison_one η i j h ht

theorem tiny {n : ℕ} (h : Scale d D n K L) :
    K ^ (-(8:ℝ)) ≤ exp (-10*L) := by
  rw [rpow_def_of_pos h.Kpos,exp_le_exp]
  linarith only [h.KL,h.L1]

omit [DecidableEq I] in
lemma remove_price {q : ℝ} (h : Scale d D (Fintype.card I) K L)
    (he : exp (-L) * q ≤ 2 * exp (-(10*L)/2)) : q ≤ exp (-L/2) := by
  apply le_of_mul_le_mul_left _ (exp_pos (-L))
  rw [← exp_add]
  exact he.trans (absorb_exp (by linarith only [h.L1]))

end LogRank.MonoidRows.Symmetry
