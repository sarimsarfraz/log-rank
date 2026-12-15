module
public import LogRank.SongZhang.LastSpec
public import LogRank.Fractional.Linear

/-!
# From posterior sign prediction to a monochromatic rectangle

Select a row basis before revealing the observation. Summing over this
basis costs at most the ambient dimension, independently of the number
of rows. A single observation outcome controls both the total variance
and the change of measure. On the columns with total squared residual
less than one, every basis sign is fixed.
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy Matrix Finset Real Fractional
open scoped Classical Matrix

variable {X Y Z ι : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype ι]

namespace Last

/-- An exponential tilt on one event transfers a probability lower
bound even when the reference law has zero atoms. -/
theorem price {p q : Law X} (hp : p.AC q) (A : X → Prop)
    {t : ℝ} (ht : 1 + p.KL q ≤ t * p.prob A) : exp (-t) ≤ q.prob A := by
  let f (x : X) := t * (if A x then 1 else 0)
  let b (x : X) := q x * exp (f x)
  have h := p.gibbs b (fun x => mul_nonneg (q.nn x) (exp_pos _).le)
    (fun x hx => mul_pos (hp x hx) (exp_pos _))
  have hi : p.E (fun x => log (b x) - log (p x)) = t * p.prob A - p.KL q := by
    rw [Law.prob_E,← Law.E_mul_left,Law.KL,← Law.E_sub]
    refine p.E_congr fun x hx => ?_
    rw [show b x = q x * exp (f x) from rfl,log_mul (hp x hx).ne' (exp_pos _).ne',log_exp]
    unfold f
    ring
  have hb : (∑ x, b x) ≤ 1 + exp t * q.prob A := by
    change q.E (fun x => exp (f x)) ≤ _
    rw [Law.prob_E,← Law.E_mul_left,← q.E_const 1,← Law.E_add]
    refine q.E_mono fun x _ => ?_
    unfold f
    split <;> simp
  rw [hi] at h
  apply le_of_mul_le_mul_left _ (exp_pos t)
  rw [← exp_add,add_neg_cancel,exp_zero]
  linarith only [h,hb,ht]

lemma quarter {p q : Law X} (hp : p.AC q) {A : X → Prop}
    (ha : 1/4 ≤ p.prob A) : exp (-(4*(1 + p.KL q))) ≤ q.prob A := by
  apply price hp
  have hn := Law.KL_nonneg hp
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + p.KL q by linarith)]

omit [Fintype X] in
/-- A single outcome has low total variance and a posterior of bounded
relative entropy. Only positive-probability outcomes are eligible. -/
theorem choose_post {ν : Law Y} (o : Obs ν Z) (S : Finset X) (M : X → Y → ℝ)
    (hr : ∑ i ∈ S, o.risk (M i) ≤ 1/64) :
    ∃ q : Law Y, q.AC ν ∧ q.KL ν ≤ 2*(1 + o.cost) ∧
      ∑ i ∈ S, variance q (M i) ≤ 1/4 := by
  let u (z : Z) := ∑ i ∈ S, variance (o.post z) (M i)
  have hu : o.q.E u ≤ 1/64 := by
    unfold u
    rw [Law.E_sum_finset _ _ (fun i z => variance (o.post z) (M i))]
    exact hr
  let C := 1 + o.cost
  have hc : 0 < C := by unfold C; linarith only [o.cost_nn]
  let w (z : Z) := (o.post z).KL ν + 8*C*u z
  have hw : o.q.E w < 2*C := by
    unfold w
    rw [Law.E_add,Law.E_mul_left]
    change o.cost + 8*C*o.q.E u < 2*C
    have hh := mul_le_mul_of_nonneg_left hu hc.le
    unfold C at *
    linarith only [hh,hc]
  obtain ⟨z,hz,h⟩ : ∃ z, 0 < o.q z ∧ w z < 2*C := by
    by_contra! he
    exact hw.not_ge (o.q.le_E_of_forall_le he)
  have hnn : 0 ≤ u z := sum_nonneg fun _ _ => variance_nonneg _ _
  have hkl := Law.KL_nonneg (o.ac hz)
  change (o.post z).KL ν + 8*C*u z < 2*C at h
  refine ⟨o.post z,o.ac hz,?_,?_⟩
  · change _ ≤ 2*C
    linarith only [h,mul_nonneg hc.le hnn]
  change u z ≤ 1/4
  apply le_of_mul_le_mul_left _ hc
  linarith only [h,hkl]

omit [Fintype X] in
/-- A common prediction with error of magnitude strictly less than one
identifies a sign. No rounding convention at zero is needed. -/
theorem good_columns (q : Law Y) (S : Finset X) (M : X → Y → ℝ)
    (hs : ∀ i y, (M i y)^2 = 1) (hu : ∑ i ∈ S, variance q (M i) ≤ 1/4) :
    ∃ (B : Y → Prop) (y₀ : Y), 3/4 ≤ q.prob B ∧ ∀ i ∈ S, ∀ y, B y → M i y = M i y₀ := by
  let u (y : Y) := ∑ i ∈ S, (M i y - q.E (M i))^2
  let B (y : Y) := u y < 1
  have he : q.E u ≤ 1/4 := by
    unfold u
    rw [Law.E_sum_finset _ _ (fun i y => (M i y - q.E (M i))^2)]
    exact hu
  have hb : 3/4 ≤ q.prob B := by
    have h : 1 - q.E u ≤ q.prob B := by
      conv_lhs => lhs; rw [← q.E_const 1]
      rw [Law.prob_E,← Law.E_sub]
      refine q.E_mono fun y _ => ?_
      split
      · exact sub_le_self 1 (show 0 ≤ u y from sum_nonneg fun _ _ => sq_nonneg _)
      next hn => exact sub_nonpos.mpr (le_of_not_gt hn)
    linarith
  obtain ⟨y₀,_,hy₀⟩ : ∃ y₀, 0 < q y₀ ∧ B y₀ := by
    have hp : 0 < q.prob B := by linarith only [hb]
    rw [Law.prob_E] at hp
    obtain ⟨y,h,h'⟩ := q.exists_of_E_pos hp
    refine ⟨y,h,?_⟩
    by_contra hh
    simp [hh] at h'
  refine ⟨B,y₀,hb,fun i hi y hy => ?_⟩
  have h (z : Y) (hz : B z) : (M i z - q.E (M i))^2 < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun j => (M j z - q.E (M j))^2)
      (fun _ _ => sq_nonneg _) hi) hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hs i y).trans (hs i y₀).symm) with ha|ha
  · exact ha
  have h₁ := h y hy
  rw [ha] at h₁
  nlinarith only [h₁,h y₀ hy₀,hs i y₀,sq_nonneg (q.E (M i))]

lemma take_sign (p : Law X) (G : X → Prop) (f : X → ℝ) (h : 1/2 ≤ p.prob G)
    (hf : ∀ x, (f x)^2 = 1) :
    ∃ c : ℝ, 1/4 ≤ p.prob (fun x => G x ∧ f x = c) := by
  have he : p.prob G ≤ p.prob (fun x => G x ∧ f x = 1) +
      p.prob (fun x => G x ∧ f x = -1) := by
    rw [Law.prob_E,Law.prob_E,Law.prob_E,← Law.E_add]
    refine p.E_mono fun x _ => ?_
    rcases sq_eq_one_iff.mp (hf x) with h|h <;>
      by_cases hg : G x <;> norm_num [hg,h]
  by_contra! hn
  linarith only [he,h,hn 1,hn (-1)]

theorem basis (G : X → Prop) (s : X → ι → ℝ) (v : Y → ι → ℝ) :
    ∃ S : Finset X, (∀ i ∈ S, G i) ∧ S.card ≤ Fintype.card ι ∧
      ∀ x, G x → ∀ y z, (∀ i ∈ S, s i ⬝ᵥ v y = s i ⬝ᵥ v z) → s x ⬝ᵥ v y = s x ⬝ᵥ v z := by
  let R := univ.filter G
  let U := (univ : Finset Y)
  let M : Matrix X Y ℝ := Matrix.of fun x y => s x ⬝ᵥ v y
  obtain ⟨S,hS,hc,hs⟩ := basis_exists M R U
  refine ⟨S,fun i hi => (mem_filter.mp (hS hi)).2,?_,?_⟩
  · let A : Matrix R ι ℝ := Matrix.of fun x i => s x.val i
    let B : Matrix ι U ℝ := Matrix.of fun i y => v y.val i
    have he : M.submatrix (fun x : R => x.val) (fun y : U => y.val) = A * B := by
      ext
      rfl
    rw [hc,rankOn,he]
    exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
  intro x hx y z he
  obtain ⟨a,ha⟩ := hs x (mem_filter.mpr ⟨mem_univ _,hx⟩)
  change M x y = M x z
  rw [ha y (mem_univ _),ha z (mem_univ _)]
  exact sum_congr rfl fun i hi => congrArg (a i * ·) (he i hi)

end Last

/-- Explicit mass bound. The row cost uses a set of probability at
least one quarter. The column cost uses probability at least 3/4. -/
theorem last_explicit (μ p : Law X) (ν : Law Y) (s : X → ι → ℝ) (v : Y → ι → ℝ)
    (o : Obs ν Z) (G : X → Prop) (hd : 0 < Fintype.card ι) (hp : p.AC μ)
    (hs : ∀ x y, (s x ⬝ᵥ v y)^2 = 1) (hg : 1/2 ≤ p.prob G)
    (hr : ∀ i, G i → o.risk (fun y => s i ⬝ᵥ v y) ≤ 1/(64*(Fintype.card ι:ℝ))) :
    ∃ (A : X → Prop) (B : Y → Prop) (c : ℝ),
      (∀ x y, A x → B y → s x ⬝ᵥ v y = c) ∧
      exp (-(10 + 4*p.KL μ + 4*o.cost)) ≤ μ.prob A * ν.prob B := by
  obtain ⟨S,hS,hc,hbasis⟩ := Last.basis G s v
  let M (x : X) (y : Y) := s x ⬝ᵥ v y
  have ht : ∑ i ∈ S, o.risk (M i) ≤ 1/64 := by
    refine (sum_le_sum (fun i hi => hr i (hS i hi))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans ?_
    have hd' : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hd
    field_simp
    exact le_rfl
  obtain ⟨q,hq,hkl,hu⟩ := Last.choose_post o S M ht
  obtain ⟨B,y₀,hb,hb'⟩ := Last.good_columns q S M hs hu
  obtain ⟨c,ha⟩ := Last.take_sign p G (fun x => M x y₀) hg (fun x => hs x y₀)
  refine ⟨fun x => G x ∧ M x y₀ = c,B,c,fun x y hx hy => ?_,?_⟩
  · exact (hbasis x hx.1 y y₀ (fun i hi => hb' i hi y hy)).trans hx.2
  have hy : exp (-(6 + 4*o.cost)) ≤ ν.prob B := by
    apply Last.price hq
    have he := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 6 + 4*o.cost by linarith only [o.cost_nn])
    linarith only [he,hkl,o.cost_nn]
  refine le_trans ?_ (mul_le_mul (Last.quarter hp ha) hy (exp_pos _).le (μ.prob_nn _))
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem last : Last := by
  intro X Y Z ι _ _ _ _ μ p ν s v o G hd hp hs hg hr
  obtain ⟨A,B,c,h,hb⟩ := last_explicit μ p ν s v o G hd hp hs hg hr
  refine ⟨A,B,c,h,(exp_le_exp.mpr ?_).trans hb⟩
  linarith only [Law.KL_nonneg hp,o.cost_nn]

end LogRank.SongZhang.Gram
