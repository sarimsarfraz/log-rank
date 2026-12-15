module
public import LogRank.SongZhang.Observation
public import LogRank.SongZhang.Inverse

/-! Second moments, posterior covariance, and revealing a sign. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι Z R : Type} [Fintype X] [Fintype ι] [Fintype Z] [Fintype R]

omit [Fintype ι] in
lemma second_psd (p : Law X) (v : X → ι → ℝ) : (second p v).PosSemidef :=
  posSemidef_sum _ fun x _ => (posSemidef_projector _).smul (p.nn x)

lemma quad_second (p : Law X) (v : X → ι → ℝ) (u : ι → ℝ) :
    quad (second p v) u = p.E (fun x => (u ⬝ᵥ v x)^2) := by
  simp only [second,quad_sum,quad_smul,quad_projector,Law.E,dotProduct_comm]

lemma trace_second (p : Law X) (v : X → ι → ℝ) (F : Mat ι) :
    p.E (fun x => quad F (v x)) = (F * second p v).trace := by
  simp only [second,Law.E,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    quad_trace,smul_eq_mul]

lemma white_quad [DecidableEq ι] {p : Law X} {v : X → ι → ℝ} (h : White p v)
    (u : ι → ℝ) : p.E (fun x => (u ⬝ᵥ v x)^2) = u ⬝ᵥ u := by
  rw [← quad_second,h,quad_one]

lemma white_trace [DecidableEq ι] {p : Law X} {v : X → ι → ℝ} (h : White p v)
    (F : Mat ι) : p.E (fun x => quad F (v x)) = F.trace := by
  rw [trace_second,h,Matrix.mul_one]

def mean (p : Law X) (v : X → ι → ℝ) : ι → ℝ := ∑ x, p x • v x

lemma dot_mean (p : Law X) (v : X → ι → ℝ) (u : ι → ℝ) :
    u ⬝ᵥ mean p v = p.E (fun x => u ⬝ᵥ v x) := by
  simp only [mean,Law.E,dotProduct_sum,dotProduct_smul,smul_eq_mul]

namespace Obs
variable {p : Law X} (o : Obs p Z)

def cov (v : X → ι → ℝ) : Mat ι :=
  ∑ z, o.q z • second (o.post z) (fun x => v x - mean (o.post z) v)

omit [Fintype ι] in
lemma cov_psd (v : X → ι → ℝ) : (o.cov v).PosSemidef :=
  posSemidef_sum _ fun z _ => (second_psd _ _).smul (o.q.nn z)

lemma cov_eval (v : X → ι → ℝ) (u : ι → ℝ) :
    quad (o.cov v) u = o.risk (fun x => u ⬝ᵥ v x) := by
  simp only [cov,quad_sum,quad_smul,quad_second,dotProduct_sub,dot_mean,
    risk,variance,Law.E]

lemma cov_bound [DecidableEq ι] {v : X → ι → ℝ} (h : White p v) :
    Dom (o.cov v) 1 := by
  intro u
  rw [cov_eval,quad_one,← white_quad h u]
  exact o.risk_le_sq _

lemma cov_mono {o' : Obs p R} (h : ∀ f, o'.risk f ≤ o.risk f) (v : X → ι → ℝ) :
    Dom (o'.cov v) (o.cov v) := by
  intro u
  rw [cov_eval,cov_eval]
  exact h _

def withSign (s : X → ℝ) : Obs p (Z × X) :=
  o.refineBy fun z => reveal (o.post z) (fun x => decide (s x = 1))

lemma withSign_cost (s : X → ℝ) : (o.withSign s).cost ≤ o.cost + 1 := by
  rw [withSign,cost_refine]
  refine add_le_add le_rfl (o.q.E_le_of_forall_le fun z _ => ?_)
  rw [reveal_cost]
  refine le_trans (Law.H_le_log_card _ univ fun x _ => mem_univ x) ?_
  rw [card_univ,Fintype.card_bool,Nat.cast_ofNat]
  linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

lemma withSign_risk (s f : X → ℝ) : (o.withSign s).risk f ≤ o.risk f :=
  o.risk_decrease _ f

lemma withSign_zero (s : X → ℝ) (hs : ∀ x, (s x)^2 = 1) :
    (o.withSign s).risk s = 0 := by
  let F := fun x => decide (s x = 1)
  let g := fun b : Bool => if b then (1:ℝ) else -1
  have e : s = g ∘ F := by
    funext x
    rcases sq_eq_one_iff.mp (hs x) with t|t <;> simp [g,F,t]
  rw [withSign,risk_refine]
  change (o.q.E fun z => (reveal (o.post z) F).risk s) = _
  conv_lhs => enter [2,z]; arg 2; rw [e]
  simp only [reveal_risk,Law.E_const]

lemma withSign_identity (s f : X → ℝ) (hs : ∀ x, (s x)^2 = 1) :
    (o.withSign s).risk (fun x => s x * f x) = (o.withSign s).risk f := by
  let F := fun x => decide (s x = 1)
  rw [withSign,risk_refine,risk_refine]
  refine o.q.E_congr fun z _ => ?_
  refine (o.post z).E_congr fun x hx => ?_
  let r := Heat.posterior (o.post z) F x
  have h (y : X) (hy : 0 < r y) : s y = s x := by
    have t := ((Heat.posterior_pos_iff (o.post z) F hx y).mp hy).2
    rcases sq_eq_one_iff.mp (hs x) with h1|h1 <;>
      rcases sq_eq_one_iff.mp (hs y) with h2|h2 <;> norm_num [F,h1,h2] at t <;> simp [h1,h2]
  have he : r.E (fun y => s y * f y) = s x * r.E f := by
    rw [← r.E_mul_left]
    exact r.E_congr fun y hy => by rw [h y hy]
  change variance r _ = variance r _
  rw [variance,variance,he]
  exact r.E_congr fun y hy => by rw [h y hy,← mul_sub,mul_pow,hs,one_mul]

end Obs
end LogRank.SongZhang.Gram
