module
public import LogRank.CheapBranch
public import LogRank.Orders
public import LogRank.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Turning the inverse theorem into subpolynomial decision trees.
All constants are chosen before the group, dimension, or sign function. -/
@[expose] public section
noncomputable section
open scoped Classical
open Real
namespace LogRank

private def permitted {G : Type} [AddCommGroup G] [Fintype G] (f : G → Bool)
    (s : AddChar G ℂ) : Prop :=
  s ∈ support f ∨ ∃ t ∈ support f, ∃ u ∈ support f, s = t - u

private lemma permitted_order {G : Type} [AddCommGroup G] [Fintype G] (f : G → Bool)
    (q : AddChar G ℂ) (hq : permitted f q) : addOrderOf q ≤ (2 * sparsity f)^4 := by
  have hp := sparsity_pos f
  have he : (2 * sparsity f ^ 2) * (2 * sparsity f ^ 2) ≤ (2 * sparsity f) ^ 4 := by
    rw [mul_pow]
    nlinarith [Nat.zero_le (sparsity f ^ 4)]
  rcases hq with hq | ⟨s, hs, t, ht, rfl⟩
  · exact (support_order f q hq).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans he)
  · refine le_trans ?_ ((Nat.mul_le_mul (support_order f s hs) (support_order f t ht)).trans he)
    apply addOrderOf_le_of_nsmul_eq_zero (mul_pos (addOrderOf_pos s) (addOrderOf_pos t))
    rw [nsmul_sub, mul_smul, mul_smul, smul_comm (addOrderOf s) (addOrderOf t) s,
      addOrderOf_nsmul_eq_zero, addOrderOf_nsmul_eq_zero, smul_zero, smul_zero, sub_self]

private lemma clog_bound {r : ℕ} (hr : 0 < r) :
    1 ≤ Nat.clog 2 ((2*r)^4) ∧
    (Nat.clog 2 ((2*r)^4) : ℝ) ≤ 10 * log (2 * (r : ℝ)) := by
  have h1 : 1 < (2*r)^4 := one_lt_pow₀ (show 1 < 2 * r by omega) (by norm_num)
  have h2 := Nat.clog_pos (by norm_num : 1 < 2) h1
  refine ⟨h2, ?_⟩
  let b := Nat.clog 2 ((2*r)^4)
  have hb : (2:ℝ) ^ b.pred < (2 * (r:ℝ)) ^ 4 := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 h1
  have hh := log_lt_log (by positivity) hb
  rw [log_pow, log_pow] at hh
  have hc : 1/2 ≤ log 2 := by simpa using log_size_lower (r := 1) (by decide)
  have hd : (b : ℝ) = b.pred + (1 : ℝ) := by
    exact_mod_cast (show b = b.pred + 1 from (Nat.succ_pred_eq_of_pos h2).symm)
  change (b : ℝ) ≤ _
  norm_num only [Nat.cast_ofNat] at hh
  linarith [log_size_lower hr, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) b.pred)]

/-- The cost calculation is independent of the group. -/
private lemma absorb {r n : ℕ} {η K₀ C : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hK : 0 < K₀) (hc : 0 < C)
    (hn : (n:ℝ) ≤ 8 * (2 * (K₀ * (2 * (r:ℝ)) ^ η) + 20 * C) *
        log (2 * (r:ℝ)) ^ 2) :
    ((n * Nat.clog 2 ((2*r)^4) : ℕ) : ℝ) ≤
      (80 * (2 * K₀ + 20 * C) / η^3 * (2:ℝ)^(η*4)) * (r : ℝ)^(η*4) := by
  let x := (2 * (r:ℝ)) ^ η
  have hr' : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  have hx : 1 ≤ x := Real.one_le_rpow (by linarith) hη.le
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hq : 2 * (K₀ * x) + 20 * C ≤ (2 * K₀ + 20 * C) * x := by
    nlinarith [mul_le_mul_of_nonneg_left hx hc.le]
  have hl : 0 ≤ log (2 * (r:ℝ)) := by linarith [log_size_lower hr]
  have hu : log (2 * (r:ℝ)) ≤ x / η := log_le_rpow_div (by positivity) hη
  have he : x ^ 4 = (2:ℝ)^(η * 4) * (r:ℝ)^(η * 4) := by
    unfold x
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    simpa using (Real.rpow_mul_natCast (show 0 ≤ 2 * (r:ℝ) by positivity) η 4).symm
  rw [Nat.cast_mul]
  calc
    _ ≤ 8 * ((2 * K₀ + 20 * C) * x) * (x / η)^2 * (10 * (x / η)) := by
      have h' : (n:ℝ) ≤ 8 * ((2 * K₀ + 20 * C) * x) * (x / η)^2 := by
        refine hn.trans ?_
        change 8 * (2 * (K₀ * x) + 20 * C) * _ ≤ _
        gcongr
      exact mul_le_mul h' ((clog_bound hr).2.trans (by gcongr)) (by positivity) (by positivity)
    _ = (80 * (2 * K₀ + 20 * C) / η^3) * x^4 := by ring
    _ = _ := by rw [he]; ring

private theorem subpower_queries (hi : InverseTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → Bool),
      ∃ n, Queries (permitted f) f n ∧ (n : ℝ) ≤ C * (sparsity f : ℝ)^ε ∧
        ((n * Nat.clog 2 ((2 * sparsity f)^4) : ℕ) : ℝ) ≤ C * (sparsity f : ℝ)^ε := by
  let η := ε / 4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / η)
  have hd1 : 1 ≤ d := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 1 / η).trans hd)
  obtain ⟨K₀, δ, hK₀, hδ, ht⟩ := hi d hd1
  have hK : 1 ≤ K₀ := by linarith
  have hK' : 0 < K₀ := by linarith
  let C := max 1 (1 / δ)
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : 0 < C := zero_lt_one.trans_le hC
  refine ⟨80 * (2 * K₀ + 20 * C) / η^3 * (2:ℝ)^ε, by positivity, ?_⟩
  intro G _ _ f
  let r := sparsity f
  have hr : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr (sparsity_pos f)
  have hx : 1 ≤ 2 * (r:ℝ) := by linarith
  let K := K₀ * (2 * (r:ℝ)) ^ η
  have hk : K₀ ≤ K := le_mul_of_one_le_right hK'.le (one_le_rpow hx hη.le)
  have hrd : (r : ℝ) ≤ K ^ d := by
    have hde : 1 ≤ η * (d:ℝ) := by linarith [(div_lt_iff₀ hη).mp hd]
    unfold K
    rw [mul_pow, ← rpow_mul_natCast (by positivity)]
    refine le_trans (b := (2 * (r : ℝ)) ^ (1:ℝ)) (by rw [rpow_one]; linarith) ?_
    exact (rpow_le_rpow_of_exponent_le hx hde).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK))
  have hQ : Covers (permitted f) f :=
    ⟨fun _ hs => .inl hs, fun s hs t ht => .inr ⟨s, hs, t, ht, rfl⟩⟩
  obtain ⟨n, hn, hb⟩ := query_budget hQ (hK'.trans_le hk) hδ hC (le_max_right _ _)
    (d := d) (ht K hk) hrd
  have hc := absorb (sparsity_pos f) hη hK' hC' hb
  rw [show η * 4 = ε by unfold η; ring] at hc
  exact ⟨n, hn, (Nat.cast_le.mpr (Nat.le_mul_of_pos_right n (clog_bound (sparsity_pos f)).1)).trans hc, hc⟩

theorem xor_of_inverse (hi : InverseTheorem) : XorSubpower := by
  intro ε hε
  obtain ⟨C, hC, hs⟩ := subpower_queries hi ε hε
  refine ⟨C, hC, fun m f => ?_⟩
  obtain ⟨n, hn, hb, _⟩ := hs (Cube m) f
  exact ⟨n, hn.toParityTree (cube_double m), hb⟩

theorem abelian_of_inverse (hi : InverseTheorem) : AbelianSubpower := by
  intro ε hε
  obtain ⟨C, hC, hs⟩ := subpower_queries hi ε hε
  refine ⟨C, hC, ?_⟩
  intro G _ _ f
  obtain ⟨n, hn, _, hb⟩ := hs G f
  have h := hn.toCharacterTree
    (fun q hq => Nat.clog_mono_right 2 (permitted_order f q hq))
  refine ⟨_, h, hb, h.protocol, ?_⟩
  rw [rank_identity G, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  gcongr

end LogRank
