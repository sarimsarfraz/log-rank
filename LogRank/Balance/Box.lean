module
public import LogRank.Balance.Potential

/-! Maximization in a closed box with a safeguard away from zero. -/
@[expose] public section
noncomputable section
namespace LogRank.Balance
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]

variable {p μ : Law M} {L : ℝ} {N : ℕ}

def floorMass (p : Law M) (a : M) : ℝ :=
  p a ^ 2 * exp (-log (Fintype.card M) - 2)

def box (p : Law M) (L : ℝ) : Set (M → ℝ) :=
  Set.Icc (floorMass p) (fun a => exp L * p a) ∩ {u | ∑ x, u x = 1}

omit [AddCommMonoid M] in
theorem floor_nonneg (p : Law M) (a : M) : 0 ≤ floorMass p a :=
  mul_nonneg (sq_nonneg _) (exp_pos _).le

omit [AddCommMonoid M] in
theorem floor_pos {a : M} (ha : 0 < p a) : 0 < floorMass p a :=
  mul_pos (pow_pos ha _) (exp_pos _)

omit [AddCommMonoid M] in
theorem box_pos (h : μ.mass ∈ box p L) (x : M) :
    0 < μ x ↔ 0 < p x := by
  exact ⟨fun hx => pos_of_mul_pos_right (hx.trans_le (h.1.2 x)) (exp_pos _).le,
    fun hx => (floor_pos hx).trans_le (h.1.1 x)⟩

omit [AddCommMonoid M] in
theorem start (p : Law M) (hL : 0 ≤ L) : p.mass ∈ box p L := by
  refine ⟨⟨fun a => ?_,fun a => ?_⟩,p.total⟩
  · have h : (1:ℝ) ≤ Fintype.card M := by
      obtain ⟨x,_⟩ := p.exists_pos
      have : Nonempty M := ⟨x⟩
      exact Nat.one_le_cast.mpr Fintype.card_pos
    exact le_trans (mul_le_of_le_one_right (sq_nonneg _)
      (exp_le_one_iff.mpr (by linarith [log_nonneg h]))) (sq_le (p.nn a) (p.le_one a))
  · exact le_mul_of_one_le_left (p.nn a) (one_le_exp_iff.mpr hL)

theorem maximizer (p : Law M) (N : ℕ) (hL : 0 ≤ L) :
    ∃ μ : Law M, μ.mass ∈ box p L ∧ IsMaxOn (potential p N) (box p L) μ.mass := by
  have hc : IsCompact (box p L) := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum univ fun x _ => continuous_apply x) continuous_const)
  obtain ⟨u,hu,h⟩ := hc.exists_isMaxOn ⟨_,start p hL⟩ (continuous_potential p N).continuousOn
  exact ⟨⟨u,fun a => (floor_nonneg p a).trans (hu.1.1 a),hu.2⟩,hu,h⟩

omit [AddCommMonoid M] in
theorem transfer {a b : M} (h : μ.mass ∈ box p L) {t : ℝ} (ht : 0 ≤ t)
    (ha : t ≤ exp L * p a - μ a) (hb : t ≤ μ b - floorMass p b) :
    line μ a b t ∈ box p L := by
  refine ⟨⟨fun x => ?_,fun x => ?_⟩,?_⟩
  · simp only [line,direction]
    split_ifs with hx hy hy <;> subst_vars <;> linarith [h.1.1 x]
  · change line μ a b t x ≤ exp L * p x
    simp only [line,direction]
    split_ifs with hx hy hy <;> subst_vars <;> linarith [h.1.2 x]
  · change (∑ x, line μ a b t x) = 1
    simp [line,direction,sum_add_distrib,← mul_sum,sum_sub_distrib,μ.total]

theorem maximal_score (h : μ.mass ∈ box p L)
    (hm : IsMaxOn (potential p N) (box p L) μ.mass) {a b : M}
    (ha : μ a < exp L * p a) (hb : floorMass p b < μ b) :
    score p μ N a ≤ score p μ N b := by
  have ha' : 0 < μ a := (box_pos h a).mpr
    (pos_of_mul_pos_right ((μ.nn _).trans_lt ha) (exp_pos _).le)
  have hb' := (floor_nonneg p b).trans_lt hb
  apply sub_nonpos.mp
  refine le_of_tendsto (deriv_potential p N ha' hb').tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha), Ioo_mem_nhdsGT (sub_pos.mpr hb)]
    with t ht ht'
  rw [zero_add, line_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (hm (transfer h ht.1.le ht.2.le ht'.2.le)))

end LogRank.Balance
