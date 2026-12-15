module

public import LogRank.ScaleTransfer.Spec
public import LogRank.CubeJets.Polar
public import LogRank.CubePower.Balance
public import LogRank.Heat.Pinsker

/-!
# Simultaneous concentration from variation over finite events

Measuring the eigenbasis of a difference gives the squared deviation bound
for every contraction, including nonsymmetric ones. A finite conditioning
argument gives the concentration rate with an absolute numerical loss.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V : Type} [Fintype X] [Fintype V] {μ ν ρ : Law X}
  {K a b r L : ℝ}

lemma Change.mono (h : Change μ ν a) (hab : a ≤ b) : Change μ ν b :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hab) (μ.nn x))

lemma Change.trans (h : Change μ ν a) (g : Change ν ρ b) : Change μ ρ (a+b) := by
  intro x
  rw [add_comm, exp_add, mul_assoc]
  exact (g x).trans (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le)

lemma Change.ac (h : Change μ ν a) : ν.AC μ :=
  fun x hx => pos_of_mul_pos_right (hx.trans_le (h x)) (exp_pos _).le

lemma Change.prob (h : Change μ ν a) (A : X → Prop) :
    ν.prob A ≤ exp a * μ.prob A := by
  simp only [Law.prob, mul_sum, mul_ite, mul_zero]
  exact sum_le_sum fun i _ => by split <;> [exact h _; exact le_rfl]

lemma change_condition (A : X → Prop) (ha : 0 < μ.prob A) :
    Change μ (μ.condition A) (-log (μ.prob A)) := by
  intro x
  rw [Law.condition_apply _ _ ha, exp_neg, exp_log ha, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by split <;> [exact le_rfl; exact μ.nn _]) ha.le

lemma prob_union (μ : Law X) (A B : X → Prop) :
    μ.prob (fun x => A x ∨ B x) ≤ μ.prob A + μ.prob B := by
  simp only [Law.prob, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := μ.nn x
  split_ifs <;> first | linarith | tauto

lemma test_pin [DecidableEq V] {σ τ : State V} (ha : σ.AC τ)
    {F : Mat V} (hf : Small F) :
    ((F * σ.A).trace - (F * τ.A).trace)^2 ≤ 4 * σ.rel τ := by
  let h := σ.psd.isHermitian.sub τ.psd.isHermitian
  let e := frame h
  let p := (basisTest e).law σ
  let q := (basisTest e).law τ
  have hm : (∑ i, |p i - q i|)^2 ≤ 4 * σ.rel τ :=
    (Heat.pinsker p q p.nn q.nn p.total q.total ((basisTest e).law_ac ha)).trans
      (mul_le_mul_of_nonneg_left ((basisTest e).dpi ha) (by norm_num))
  have he : e.op h.eigenvalues = σ.A - τ.A := spectral _
  have hd : |(F * σ.A).trace - (F * τ.A).trace| ≤ ∑ i, |p i - q i| := by
    rw [← trace_sub, ← Matrix.mul_sub, ← he, e.trace_op]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hh : p i - q i = h.eigenvalues i := by
      rw [show p i = _ from measure_basis e σ i, show q i = _ from measure_basis e τ i,
        ← quad_sub]
      exact (congrArg (fun A => quad A (e.U.col i)) he.symm).trans (e.op_basis _ _)
    rw [hh, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((contract_quad hf _).trans_eq (e.col_unit i))
  exact (sq_le_sq.mpr (hd.trans (le_abs_self _))).trans hm

lemma event_control [DecidableEq V] (s : Signal μ V) (hk : 0 < K)
    (h : s.Balanced K) {A : X → Prop} (ha : 0 < μ.prob A)
    {F : Mat V} (hf : Small F) :
    K * ((μ.condition A).E (fun x => quad F (s.v x)) - μ.E (fun x => quad F (s.v x)))^2 ≤
      4 * (1 - log (μ.prob A)) := by
  have hs := test_pin (s.event_abs A) hf
  rw [← Ensemble.mean_test, ← Ensemble.mean_test] at hs
  refine (mul_le_mul_of_nonneg_left hs hk.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.balanced_rel hk.le h ha) (by norm_num)

lemma tails_of_control {f : X → ℝ}
    (h : ∀ A : X → Prop, 0 < μ.prob A →
      4 * K^a * ((μ.condition A).E f - μ.E f)^2 ≤ 1 - log (μ.prob A)) :
    Tails μ K a f := by
  intro t ht
  rcases le_total (K^a * t^2) (1/2) with hsmall | hbig
  · refine (μ.prob_le_one _).trans ?_
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _), ← le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    refine hsmall.trans ?_
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  have hb {A : X → Prop} (ha : 0 < μ.prob A → t ≤ |(μ.condition A).E f - μ.E f|) :
      μ.prob A ≤ exp (-(K^a) * t^2) := by
    rcases (μ.prob_nn A).eq_or_lt with h₀|h₀
    · exact h₀.ge.trans (exp_pos _).le
    have hk := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/2).trans_le hbig) (sq_nonneg _)
    have hs : t^2 ≤ ((μ.condition A).E f - μ.E f)^2 :=
      sq_le_sq.mpr (by rw [abs_of_pos ht]; exact ha h₀)
    rw [← log_le_iff_le_exp h₀]
    linarith [mul_le_mul_of_nonneg_left hs hk.le, h A h₀]
  let A := fun x => t < f x - μ.E f
  let B := fun x => t < -(f x - μ.E f)
  have h₁ : μ.prob A ≤ exp (-(K^a) * t^2) := hb fun hp => by
    have he : t + μ.E f ≤ (μ.condition A).E f :=
      Law.le_E_of_forall_le _ fun x hx =>
        (le_sub_iff_add_le.mp (((μ.condition_pos_iff _ hp x).mp hx).2 : t < _).le)
    exact (le_sub_iff_add_le.mpr he).trans (le_abs_self _)
  have h₂ : μ.prob B ≤ exp (-(K^a) * t^2) := hb fun hp => by
    have he : (μ.condition B).E f ≤ μ.E f - t := by
      refine Law.E_le_of_forall_le _ fun x hx => ?_
      have hx' : t < -(f x - μ.E f) := ((μ.condition_pos_iff _ hp x).mp hx).2
      linarith
    exact le_trans (by linarith) (neg_le_abs _)
  rw [two_mul]
  refine (μ.prob_mono (P := fun x => t < |f x - μ.E f|) (Q := fun x => A x ∨ B x)
    (fun x hx => ?_)).trans ((prob_union _ _ _).trans (add_le_add h₁ h₂))
  exact (lt_abs.mp hx).imp_right (fun hy => by unfold B; linarith)


/-- Cost of simultaneous concentration for a fixed normalized signal. -/
lemma select_tests (s : Signal μ V) (hK : 0 < K) (hL : 0 < L) :
    ∃ ν : Law X, Change μ ν (16 * K^a * L^2 * log (Fintype.card V : ℝ)) ∧
      ∀ F : Mat V, Small F → Tails ν K a (fun x => L * quad F (s.v x)) := by
  let T := 16 * K^a * L^2
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨A,hA,hcost,hs⟩ := s.select ht.le
  refine ⟨μ.condition A, (change_condition _ hA).mono hcost, fun F hF => ?_⟩
  apply tails_of_control
  intro B hB
  have hu := event_control _ ht hs hB hF
  rw [Law.E_mul_left, Law.E_mul_left, ← mul_sub, mul_pow]
  change T * (((μ.condition A).condition B).E (fun x => quad F (s.v x)) -
    (μ.condition A).E (fun x => quad F (s.v x)))^2 ≤ _ at hu
  unfold T at hu
  linarith only [hu]

end LogRank.ScaleTransfer
