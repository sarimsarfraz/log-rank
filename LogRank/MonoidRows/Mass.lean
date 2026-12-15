module
public import LogRank.MonoidRows.Posterior

/-! Normalization and marginals of the explicit posterior arrays. -/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommMonoid G] (η : Law G)

theorem walk_prob (n : ℕ) (A : G → Prop) :
    (MonoidHeat.walk η (n+1)).prob A =
      η.E (fun a => (MonoidHeat.walk η n).prob (fun t => A (a+t))) := by
  simp only [prob_E,MonoidHeat.E_walk_succ]

theorem walk_mass (n : ℕ) (q : G) :
    MonoidHeat.walk η (n+1) q =
      η.E (fun a => (MonoidHeat.walk η n).prob (fun t => a+t=q)) := by
  rw [← walk_prob η n (fun t => t=q),prob]
  simp

theorem walk_pos {n : ℕ} {a u : G}
    (ha : 0 < η a) (hu : 0 < MonoidHeat.walk η n u) :
    0 < MonoidHeat.walk η (n+1) (a+u) := by
  rw [walk_mass,E]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun b _ =>
    mul_nonneg (η.nn b) ((MonoidHeat.walk η n).prob_nn (fun t => b+t = a+u))) (mem_univ a))
  exact mul_pos ha (hu.trans_le ((MonoidHeat.walk η n).prob_ge (fun t => a+t=a+u) rfl))

theorem p_nn (n : ℕ) (q a : G) : 0 ≤ p η n q a :=
  div_nonneg (mul_nonneg (η.nn _) ((MonoidHeat.walk η _).prob_nn _)) ((MonoidHeat.walk η _).nn _)

theorem b_nn (n : ℕ) (q a c : G) : 0 ≤ b η n q a c :=
  div_nonneg (mul_nonneg (mul_nonneg (η.nn _) (η.nn _))
      ((MonoidHeat.walk η _).prob_nn _)) ((MonoidHeat.walk η _).nn _)

theorem F_nn (n : ℕ) (u a : G) : 0 ≤ F η n u a :=
  η.E_nonneg fun _ => p_nn η _ _ _

theorem gap_nn (n : ℕ) (q : G) : 0 ≤ gap η n q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem b_comm (n : ℕ) (q a c : G) : b η n q a c = b η n q c a := by
  simp only [b,mul_comm (η a),add_left_comm a c]

theorem p_total {n : ℕ} (hn : 1 ≤ n) {q : G} (hq : 0 < MonoidHeat.walk η n q) :
    ∑ a, p η n q a = 1 := by
  simp only [p,← sum_div]
  change (η.E fun a => (MonoidHeat.walk η (n-1)).prob (fun t => a+t=q)) / _ = _
  rw [← walk_mass,Nat.sub_add_cancel hn,div_self hq.ne']

theorem p_le_one {n : ℕ} (hn : 1 ≤ n) (q a : G) : p η n q a ≤ 1 := by
  rcases ((MonoidHeat.walk η n).nn q).eq_or_lt with h|h
  · rw [p,← h,div_zero]; exact zero_le_one
  rw [← p_total η hn h]
  exact single_le_sum (fun z _ => p_nn η n q z) (mem_univ a)

theorem F_le_one {n : ℕ} (hn : 1 ≤ n) (u a : G) : F η n u a ≤ 1 :=
  η.E_le_of_forall_le fun _ _ => p_le_one η hn _ _

theorem b_marginal {n : ℕ} (hn : 2 ≤ n) (q a : G) :
    ∑ c, b η n q a c = p η n q a := by
  simp only [b,p,← sum_div,mul_assoc,← mul_sum]
  rw [show n-1 = n-2+1 by omega,walk_prob]
  rfl

theorem b_total {n : ℕ} (hn : 2 ≤ n) {q : G} (hq : 0 < MonoidHeat.walk η n q) :
    ∑ a, ∑ c, b η n q a c = 1 := by
  simp only [b_marginal η hn,p_total η (show 1 ≤ n by omega) hq]

theorem b_le_p {n : ℕ} (hn : 2 ≤ n) (q a c : G) : b η n q a c ≤ p η n q a := by
  rw [← b_marginal η hn]
  exact single_le_sum (fun z _ => b_nn η n q a z) (mem_univ c)

theorem b_ac {n : ℕ} (hn : 2 ≤ n) {q a c : G} (h : 0 < b η n q a c) :
    0 < p η n q a * p η n q c :=
  mul_pos (h.trans_le (b_le_p η hn _ _ _))
    (h.trans_le ((b_comm η n q a c).le.trans (b_le_p η hn _ _ _)))

end LogRank.MonoidRows
