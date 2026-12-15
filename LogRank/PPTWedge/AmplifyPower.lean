module
public import LogRank.PPTWedge.AmplifyProduct
public import LogRank.PPTWedge.Main

/-! Perfect acceptance and the explicit product bound under repeated grouping by site. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J]

lemma perfect_trace {M : Mat A} (hp : M.PosSemidef) (ρ : State A)
    (he : (M * ρ.A).trace.re = 1) : (M * ρ.A).trace = 1 := by
  have h : conj (M * ρ.A).trace = (M * ρ.A).trace := by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hp.isHermitian.eq,
      ρ.psd.isHermitian.eq, trace_mul_comm]
  rw [← Complex.conj_eq_iff_re.mp h, he, Complex.ofReal_one]

lemma Perfect.stack [DecidableEq I] {M : Mat (A × A)} {N : Mat (B × B)}
    {u : (I → A) → ℂ} {v : (I → B) → ℂ} {hu : ∑ x, ‖u x‖ ^ 2 = 1}
    {hv : ∑ x, ‖v x‖ ^ 2 = 1} (hm : Perfect M u hu) (hn : Perfect N v hv)
    (hp : M.PosSemidef) (hq : N.PosSemidef) :
    Perfect (paired M N) (Wedge.stack u v) (stack_unit hu hv) := by
  intro i j h
  rw [stack_marginal hu hv, paired_trace, perfect_trace hp _ (hm i j h), perfect_trace hq _ (hn i j h),
    one_mul, Complex.one_re]

lemma Example.mul {k d e : ℕ} {p q : ℝ} (h : Example k d p) (g : Example k e q) (hq : 0 ≤ q) :
    Example k (d * e) (p * q) := by
  obtain ⟨X, _, u, M, rfl, hs, hp, hc, hsep, hm, hu, he⟩ := h
  obtain ⟨Y, _, v, N, rfl, gs, gp, gc, gsep, gn, hv, ge⟩ := g
  refine ⟨X × Y, inferInstance, stack u v, paired M N, Fintype.card_prod _ _, ?_, paired_psd hp gp,
    ?_, hsep.paired gsep, paired_bound hsep hm gn hq, stack_unit hu hv, he.stack ge hp gp⟩
  · intro σ s
    exact congrArg₂ (· * ·) (hs σ (fun i => (s i).1)) (gs σ (fun i => (s i).2))
  · have h' := paired_complement hc gc gp
    convert h' using 2
    congr
    exact Subsingleton.elim _ _

/-- The factor count is arbitrary. Site count does not change. -/
theorem Example.power {k d n : ℕ} {p : ℝ} (h : Example k d p) (hp : 0 ≤ p) (hn : 1 ≤ n) :
    Example k (d ^ n) (p ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h hp

theorem amplified {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Example k ((4 * k).choose 4 ^ n) ((2 / 3) ^ n) :=
  (counterexample hk).power (by norm_num) hn

end LogRank.PPT.Wedge
