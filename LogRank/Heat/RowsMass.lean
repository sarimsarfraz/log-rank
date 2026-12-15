module
public import LogRank.Heat.RowsPosterior

/-! Normalization and marginals of the explicit posterior arrays. -/

@[expose] public section
noncomputable section
namespace LogRank.Heat.Rows
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)

theorem p_nn (n : ℕ) (q a : G) : 0 ≤ p η n q a :=
  div_nonneg (mul_nonneg (η.nn _) ((η.walk _).nn _)) ((η.walk _).nn _)

theorem b_nn (n : ℕ) (q a c : G) : 0 ≤ b η n q a c :=
  div_nonneg (mul_nonneg (mul_nonneg (η.nn _) (η.nn _))
      ((η.walk _).nn _)) ((η.walk _).nn _)

theorem F_nn (n : ℕ) (u a : G) : 0 ≤ F η n u a :=
  η.E_nonneg fun _ => p_nn η _ _ _

theorem gap_nn (n : ℕ) (q : G) : 0 ≤ gap η n q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem b_comm (n : ℕ) (q a c : G) : b η n q a c = b η n q c a := by
  rw [b,b,mul_comm (η a),sub_right_comm]

theorem p_total {n : ℕ} (hn : 1 ≤ n) {q : G} (hq : 0 < η.walk n q) :
    ∑ a, p η n q a = 1 := by
  have h : (η ⊛ η.walk (n-1)) = η.walk n := by
    rw [← walk_succ,Nat.sub_add_cancel hn]
  simp only [p,← sum_div]
  change (η.E fun a => η.walk (n-1) (q-a)) / _ = _
  rw [← conv_apply,h,div_self hq.ne']

theorem p_le_one {n : ℕ} (hn : 1 ≤ n) (q a : G) : p η n q a ≤ 1 := by
  rcases ((η.walk n).nn q).eq_or_lt with h|h
  · rw [p,← h,div_zero]; exact zero_le_one
  rw [← p_total η hn h]
  exact single_le_sum (fun z _ => p_nn η n q z) (mem_univ a)

theorem F_le_one {n : ℕ} (hn : 1 ≤ n) (u a : G) : F η n u a ≤ 1 :=
  η.E_le_of_forall_le fun _ _ => p_le_one η hn _ _

theorem b_marginal {n : ℕ} (hn : 2 ≤ n) (q a : G) :
    ∑ c, b η n q a c = p η n q a := by
  have h : (η ⊛ η.walk (n-2)) = η.walk (n-1) := by
    rw [← walk_succ,show n-2+1 = n-1 by omega]
  simp only [b,p,← sum_div,mul_assoc,← mul_sum]
  change (η a * η.E (fun c => η.walk (n-2) (q-a-c))) / _ = _
  rw [← conv_apply,h]

theorem b_total {n : ℕ} (hn : 2 ≤ n) {q : G} (hq : 0 < η.walk n q) :
    ∑ a, ∑ c, b η n q a c = 1 := by
  simp only [b_marginal η hn,p_total η (show 1 ≤ n by omega) hq]

theorem b_le_p {n : ℕ} (hn : 2 ≤ n) (q a c : G) : b η n q a c ≤ p η n q a := by
  rw [← b_marginal η hn]
  exact single_le_sum (fun z _ => b_nn η n q a z) (mem_univ c)

theorem b_ac {n : ℕ} (hn : 2 ≤ n) {q a c : G} (h : 0 < b η n q a c) :
    0 < p η n q a * p η n q c :=
  mul_pos (h.trans_le (b_le_p η hn _ _ _))
    (h.trans_le ((b_comm η n q a c).le.trans (b_le_p η hn _ _ _)))

end LogRank.Heat.Rows
