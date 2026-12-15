module

public import LogRank.SongZhang.RegularSpec
public import LogRank.SongZhang.Algebra
public import LogRank.PowersRegular.Stationary
public import LogRank.Heat.Posterior

/-!
# Stationarity on an arbitrary support with an adaptive positive definite correction
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Adaptive
open Entropy Entropy.Law PowersEntropy Matrix Finset Real Gram
open scoped Classical Matrix ComplexOrder

variable {X α ι : Type} [Fintype X] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {a : X → α → ℝ} {p₀ p q : Law X} {R T : Mat α} {ε V : ℝ}

open PowersRegular (score)

omit [Fintype α] [DecidableEq α] in
lemma second_psd (a : X → α → ℝ) (p : Law X) : (second p a).PosSemidef :=
  PowersRegular.moment_psd a p.nn

omit [DecidableEq α] in
lemma quad_second (a : X → α → ℝ) (p : Law X) (v : α → ℝ) :
    quad (second p a) v = p.E fun x => (a x ⬝ᵥ v)^2 := by
  simp only [second,quad_sum,quad_smul,quad_projector,Law.E]

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] in
lemma map_second (a : X → α → ℝ) (p : Law X) (U : Matrix ι α ℝ) :
    U * second p a * Uᵀ = second p (fun x => U *ᵥ a x) := by
  simp only [second,projector,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

/-- Covariance with a positive definite correction that can vary with the support. -/
def cov (a : X → α → ℝ) (p : Law X) (ε : ℝ) (R : Mat α) : Mat α :=
  ε • R + second p a

omit [DecidableEq α] [Fintype α] in
lemma cov_pd (a : X → α → ℝ) (p : Law X) (hR : R.PosDef) (hε : 0 < ε) :
    (cov a p ε R).PosDef :=
  (hR.smul hε).add_posSemidef (second_psd _ _)

def cost (a : X → α → ℝ) (p₀ p : Law X) (ε V : ℝ) (R : Mat α) :=
  V * p.KL p₀ + log (cov a p ε R).det

/-- The first and finite variations of the objective on a fixed face. -/
structure Stable (a : X → α → ℝ) (p₀ p : Law X) (ε V : ℝ) (R T : Mat α) : Prop where
  ac : p.AC p₀
  pd : R.PosDef
  white : T * cov a p ε R * Tᵀ = 1
  constant : ∃ c : ℝ, ∀ x, 0 < p x → V * (log (p x) - log (p₀ x)) + score T a 1 x = c
  shift : ∀ q : Law X, q.AC p →
    (T * cov a q ε R * Tᵀ).trace - Fintype.card α - log (T * cov a q ε R * Tᵀ).det ≤
      V * q.KL p

lemma stable_exists (a : X → α → ℝ) (hq : q.AC p₀) (hR : R.PosDef) (hε : 0 < ε)
    (hV : 0 < V) :
    ∃ (p : Law X) (T : Mat α), Stable a p₀ p ε V R T ∧ p.AC q ∧ q.AC p ∧
      cost a p₀ p ε V R ≤ cost a p₀ q ε V R := by
  let E := fun x => 0 < q x
  obtain ⟨x,hx⟩ := q.exists_pos
  have hE := lt_of_lt_of_le (hq x hx) (p₀.prob_ge E hx)
  let r := p₀.condition E
  have he (y) : 0 < r y ↔ 0 < q y := by
    rw [show r = p₀.condition E from rfl,p₀.condition_pos_iff E hE]
    exact ⟨And.right,fun h => ⟨hq y h,h⟩⟩
  obtain ⟨U,hU⟩ := PowersRegular.whiten hR
  let b := fun x => U *ᵥ a x
  have hc (s : Law X) : U * cov a s ε R * Uᵀ = PowersRegular.ridge b s ε := by
    rw [cov,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hU,map_second]
    rfl
  obtain ⟨p,hp⟩ := PowersRegular.exists_optimal r b hε V⁻¹
  obtain ⟨S,hS⟩ := PowersRegular.whiten (PowersRegular.ridge_pd b p hε)
  let T := S * U
  have hT (s : Law X) :
      T * cov a s ε R * Tᵀ = S * PowersRegular.ridge b s ε * Sᵀ := by
    rw [← hc s,show T = S * U from rfl,transpose_mul]
    simp only [Matrix.mul_assoc]
  have post := hp.posterior hε (inv_pos.mpr hV) hS
  have hpq : p.AC q := fun y hy => (he y).mp (hp.ac y hy)
  have hqr : q.AC r := fun y => (he y).mpr
  have hqp : q.AC p := by rw [post]; exact hqr.trans (PowersRegular.AC_tilt _ _)
  have hr (y) (hy : 0 < q y) : log (r y) = log (p₀ y) - log (p₀.prob E) := by
    rw [show r = p₀.condition E from rfl,p₀.condition_apply E hE,ite_eq_left (show E y from hy),
        log_div (hq y hy).ne' hE.ne']
  refine ⟨p,T,⟨hpq.trans hq,hR,(hT p).trans hS,?_,?_⟩,hpq,hqp,?_⟩
  · let f := fun y => -(V⁻¹ * score S b 1 y)
    refine ⟨-V * (log (p₀.prob E) + log (PowersRegular.Z r f)),fun y hy => ?_⟩
    have hy' : log (p y) = log (r y) + f y - log (PowersRegular.Z r f) := by
      rw [post]
      exact PowersRegular.log_tilt _ _ _ (hp.ac y hy)
    have hscore : score T a 1 y = score S b 1 y := by
      simp only [score,T,b,mulVec_mulVec]
    rw [hy',hr _ (hpq _ hy),hscore]
    dsimp only [f]
    field_simp
    ring
  · intro s hs
    rw [hT s]
    exact (inv_mul_le_iff₀ hV).mp (hp.shift_cost hε (inv_pos.mpr hV) hS hs)
  · have eqKL {s : Law X} (hs : s.AC q) : s.KL r = s.KL p₀ + log (p₀.prob E) := by
      rw [KL,KL,← s.E_const (log _),← E_add]
      refine s.E_congr fun y hy => ?_
      rw [hr _ (hs _ hy)]
      ring
    have eqd (s : Law X) :
        log (PowersRegular.ridge b s ε).det = log (cov a s ε R).det - log R.det := by
      rw [← hc s]
      exact (PowersRegular.logdet_whiten (cov_pd a s hR hε) hR hU).2
    have hl := hp.value q hqr
    rw [eqKL hpq,eqKL (AC.refl q),eqd,eqd] at hl
    have hh := mul_le_mul_of_nonneg_left hl hV.le
    simp only [mul_add,← mul_assoc V V⁻¹,mul_inv_cancel₀ hV.ne'] at hh
    unfold cost
    linarith only [hh]

namespace Stable

variable (h : Stable a p₀ p ε V R T)
include h

lemma score_eq (x : X) (hx : 0 < p x) :
    V * (log (p x) - log (p₀ x)) + score T a 1 x =
      V * p.KL p₀ + p.E (score T a 1) := by
  obtain ⟨c,hc⟩ := h.constant
  rw [hc x hx,KL,← E_mul_left,← E_add]
  exact (p.E_const c).symm.trans (p.E_congr fun y hy => (hc y hy).symm)

lemma first (hq : q.AC p) :
    V * q.KL p₀ + q.E (score T a 1) =
      V * q.KL p + (V * p.KL p₀ + p.E (score T a 1)) := by
  rw [KL,KL,← E_mul_left,← E_mul_left,← E_add,← q.E_const (V * p.KL p₀ + _),← E_add]
  exact q.E_congr fun x hx => by
    rw [← h.score_eq x (hq x hx)]
    ring

omit h in
lemma tr_cov (a : X → α → ℝ) (p : Law X) (T R : Mat α) (ε : ℝ) :
    (T * cov a p ε R * Tᵀ).trace =
      ε * (T * R * Tᵀ).trace + p.E (score T a 1) := by
  rw [cov,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,trace_add,
    trace_smul,smul_eq_mul,PowersRegular.score_trace,Matrix.one_mul]
  rfl

lemma tr_eq :
    ε * (T * R * Tᵀ).trace + p.E (score T a 1) = Fintype.card α := by
  rw [← tr_cov,h.white,trace_one]

lemma tr_le : ε * (T * R * Tᵀ).trace ≤ Fintype.card α := by
  rw [← h.tr_eq]
  exact le_add_of_nonneg_right (p.E_nonneg fun _ => quad_nonneg PosSemidef.one _)

lemma score_le (hε : 0 < ε) : p.E (score T a 1) ≤ Fintype.card α := by
  rw [← h.tr_eq]
  refine le_add_of_nonneg_left (mul_nonneg hε.le ?_)
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (h.pd.posSemidef.mul_mul_conjTranspose_same _).trace_nonneg

/-- Changing both the law and the correction. The first variation in the law
cancels, even for a new point on the boundary of the face. -/
lemma compare (hε : 0 < ε) (hq : q.AC p) {S : Mat α} (hS : S.PosDef) :
    cost a p₀ q ε V S ≤ cost a p₀ p ε V R + V * q.KL p +
      (ε * (T * S * Tᵀ).trace - ε * (T * R * Tᵀ).trace) := by
  obtain ⟨hp,he⟩ := PowersRegular.logdet_whiten (cov_pd a q hS hε) (cov_pd a p h.pd hε) h.white
  have hl := PowersRegular.logdet_trace hp
  rw [he,tr_cov] at hl
  unfold cost
  linarith only [hl,h.tr_eq,h.first hq]

end Stable

end LogRank.SongZhang.Adaptive
