module
public import LogRank.Tangent.Series

/-! The exact series bound for real unit-vector configurations. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]


namespace Cloud.Growth
variable {D : Cloud X} {d : ℕ} {a : ℝ}

theorem entropy (h : D.Growth d a) (ha : 0 ≤ a) (p : Law X) (m : ℕ) :
    D.H p m ≤ ∑ n ∈ range m, rate d a n := by
  induction m with
  | zero => simp [D.H_zero p]
  | succ m ih =>
    rw [sum_range_succ]
    exact (sub_le_iff_le_add'.mp (h.single ha p m)).trans (add_le_add_left ih _)

omit [DecidableEq X] in
theorem all_weights (h : D.Growth d a) (ha : 0 < a) (ha' : a ≤ 2)
    (hd : D.Distinct) (p : Law X) :
    p.H ≤ ∑' n, rate d a n := by
  exact D.entropy_bound p hd fun m =>
    (h.entropy ha.le p m).trans ((rate_summable ha ha' d).sum_le_tsum _
      (fun n _ => rate_nn ha.le d n))

omit [DecidableEq X] in
theorem lines [Nonempty X] (h : D.Growth d a) (ha : 0 < a) (ha' : a ≤ 2)
    (hd : D.Distinct) :
    log (Fintype.card X:ℝ) ≤ ∑' n, log (1 + d*a / ((1+a)^(n+1)-1)) ∧
    (∑' n, log (1 + d*a / ((1+a)^(n+1)-1))) ≤ series_bound d a := by
  simp_rw [← rate_eq d ha]
  exact ⟨D.cardinality_bound hd (fun m => (h.entropy ha.le _ m).trans
    ((rate_summable ha ha' d).sum_le_tsum _ (fun n _ => rate_nn ha.le d n))),
    tsum_bound ha ha' d⟩

omit [DecidableEq X] in
theorem bound [Nonempty X] {L : ℝ} {r : ℕ} (h : D.Growth d (4/L))
    (hl : 2 ≤ L) (hr : d ≤ r) (hd : D.Distinct) :
    log (Fintype.card X:ℝ) ≤ 24*L*log (2+(r:ℝ)/L)^2 := by
  have hl' : 0 < L := by linarith
  obtain ⟨h₁,h₂⟩ := h.lines (by positivity) (by rw [div_le_iff₀ hl']; linarith) hd
  exact h₁.trans (h₂.trans (series_simplify hl' hr))

end Cloud.Growth
end LogRank.Tangent
