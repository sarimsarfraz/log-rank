module
public import LogRank.MonoidRows.Twins.Basic

/-!
# Distribution of the duplicated input

Restrict to outcomes on which the weak average is large. After
multiplication by this threshold, any event involving the original
outputs and the fresh input is dominated by its probability with
an independent fresh letter.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  (η : Law G) (i j : I)

theorem replica_probability {t : Pair I G} (ht : 0 < draw η I t) (P : G → Prop) :
    weakMass η i j t * (replica η i j t).prob (fun s => P (s.1 i)) =
      η.E (fun z => p η (Fintype.card I) (rest t.1 i + z) (t.2 j) *
        (if P z then 1 else 0)) := by
  rw [prob_E]
  exact replica_formula η i j ht (fun z => if P z then 1 else 0)

theorem replica_dom {t : Pair I G} (ht : 0 < draw η I t) (P : G → Prop) :
    weakMass η i j t * (replica η i j t).prob (fun s => P (s.1 i)) ≤ η.prob P := by
  rw [replica_probability η i j ht P,prob_E]
  refine η.E_mono fun z _ => ?_
  by_cases h : P z
  · rw [ite_eq_left h,mul_one]
    exact p_le_one η (Fintype.card_pos_iff.mpr ⟨i⟩) _ _
  rw [ite_eq_right h,mul_zero]

theorem twin_expect (P : Pair I G → Pair I G → Prop) :
    (twins η i j).prob (fun w => P w.1 w.2) =
      (draw η I).E (fun t => (replica η i j t).prob (P t)) := by
  simp only [prob_E,E_twins]

theorem twins_dom (B : ℝ) (P : (I → G) → G → Prop) :
    B * (twins η i j).prob (fun w => B ≤ weakMass η i j w.1 ∧ P w.1.2 (w.2.1 i)) ≤
      (η.samples I).E (fun y => η.prob (P y)) := by
  rw [twin_expect η i j (fun t s => B ≤ weakMass η i j t ∧ P t.2 (s.1 i)),
    ← E_mul_left,← E_right η (fun y => η.prob (P y))]
  refine (draw η I).E_mono fun t ht => ?_
  by_cases h : B ≤ weakMass η i j t
  · simp only [h,true_and]
    exact (mul_le_mul_of_nonneg_right h (Law.prob_nn _ _)).trans (replica_dom η i j ht (P t.2))
  simpa [h,prob] using η.prob_nn (P t.2)

theorem twins_pair_dom (B : ℝ) (P : G → G → G → Prop) :
    B * (twins η i j).prob (fun w => B ≤ weakMass η i j w.1 ∧
      P (w.1.2 j) (rest w.1.2 j) (w.2.1 i)) ≤
      η.E (fun a => (MonoidHeat.walk η (Fintype.card I-1)).E fun v => η.prob (P a v)) := by
  rw [← E_one_rest η j (fun a v => η.prob (P a v))]
  exact twins_dom η i j B (fun y => P (y j) (rest y j))

theorem twins_sum_dom (B : ℝ) (P : G → G → Prop) :
    B * (twins η i j).prob (fun w => B ≤ weakMass η i j w.1 ∧
      P (w.1.2 j) (rest w.1.2 j + w.2.1 i)) ≤
      η.E (fun a => (MonoidHeat.walk η (Fintype.card I)).prob (P a)) := by
  refine (twins_pair_dom η i j B (fun a v z => P a (v+z))).trans_eq ?_
  refine η.E_congr fun a _ => ?_
  have hn : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have h := walk_prob η (Fintype.card I - 1) (P a)
  rw [Nat.sub_add_cancel hn] at h
  rw [h]
  simp only [prob_E]
  rw [E_comm]
  simp only [add_comm]

theorem twins_swap_dom (B : ℝ) (P : G → G → Prop) :
    B * (twins η i j).prob (fun w => B ≤ weakMass η i j w.1 ∧
      P (w.2.2 j) (rest w.2.2 j + w.1.1 i)) ≤
      η.E (fun a => (MonoidHeat.walk η (Fintype.card I)).prob (P a)) := by
  refine le_trans ?_ (twins_sum_dom η i j B P)
  apply le_of_eq
  congr 1
  rw [← twins_swap η i j (fun w => B ≤ weakMass η i j w.1 ∧
    P (w.1.2 j) (rest w.1.2 j + w.2.1 i))]
  refine prob_congr_on _ fun w hw => ?_
  rw [weakMass_eq η i j (t := w.1) (s := w.2) hw]

end LogRank.MonoidRows
