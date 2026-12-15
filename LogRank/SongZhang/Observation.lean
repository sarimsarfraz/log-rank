module
public import LogRank.SongZhang.Basic

/-! An observation represented by its output law and the corresponding posterior laws. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Z T : Type} [Fintype X] [Fintype Z] [Fintype T]

structure Obs (p : Law X) (Z : Type) [Fintype Z] where
  q : Law Z
  post : Z → Law X
  mix : q.bind post = p

def variance (p : Law X) (f : X → ℝ) : ℝ := p.E fun x => (f x - p.E f)^2

lemma variance_le (p : Law X) (f : X → ℝ) (c : ℝ) :
    variance p f ≤ p.E (fun x => (f x - c)^2) := by
  have h (b : ℝ) : p.E (fun x => (f x - b)^2) =
      p.E (fun x => (f x)^2) - 2*b*p.E f + b^2 := by
    rw [← p.E_mul_left,← p.E_sub,← p.E_const (b^2),← p.E_add]
    exact p.E_congr fun _ _ => by ring
  rw [variance,h,h]
  linarith [sq_nonneg (p.E f - c)]

lemma variance_nonneg (p : Law X) (f : X → ℝ) : 0 ≤ variance p f :=
  p.E_nonneg fun _ => sq_nonneg _

namespace Obs
variable {p : Law X} (o : Obs p Z)

def cost : ℝ := o.q.E fun z => (o.post z).KL p

def risk (f : X → ℝ) : ℝ := o.q.E fun z => variance (o.post z) f

lemma ac {z : Z} (hz : 0 < o.q z) : (o.post z).AC p := by
  have h := o.q.ac_bind o.post hz
  rwa [o.mix] at h

lemma cost_nn : 0 ≤ o.cost := by
  exact o.q.le_E_of_forall_le fun z hz => Law.KL_nonneg (o.ac hz)

lemma avg (f : X → ℝ) : o.q.E (fun z => (o.post z).E f) = p.E f := by
  rw [← Law.E_bind,o.mix]

lemma avg_kl (r : Law X) :
    o.q.E (fun z => (o.post z).KL r) = o.cost + p.KL r := by
  rw [Law.KL_chain,o.mix,cost]

lemma risk_le (f : X → ℝ) (b : Z → ℝ) :
    o.risk f ≤ o.q.E (fun z => (o.post z).E fun x => (f x - b z)^2) :=
  o.q.E_mono fun z _ => variance_le _ f (b z)

lemma risk_nn (f : X → ℝ) : 0 ≤ o.risk f :=
  o.q.E_nonneg fun _ => variance_nonneg _ _

lemma risk_le_sq (f : X → ℝ) : o.risk f ≤ p.E (fun x => (f x)^2) := by
  simpa only [sub_zero,o.avg] using o.risk_le f (fun _ => 0)

lemma risk_triangle (f g : X → ℝ) :
    o.risk f ≤ 2 * p.E (fun x => (f x - g x)^2) + 2 * o.risk g := by
  refine (o.risk_le f fun z => (o.post z).E g).trans ?_
  rw [← o.avg,risk,← Law.E_mul_left,← Law.E_mul_left,← Law.E_add]
  refine o.q.E_mono fun z _ => ?_
  rw [variance,← Law.E_mul_left,← Law.E_mul_left,← Law.E_add]
  exact (o.post z).E_mono fun x _ => by nlinarith [sq_nonneg (f x - 2*g x + (o.post z).E g)]

def trivial (p : Law X) : Obs p Unit where
  q := Law.atom ()
  post := fun _ => p
  mix := Law.ext_E fun f => by rw [Law.E_bind,Law.atom_E]

lemma trivial_cost (p : Law X) : (trivial p).cost = 0 := by
  simp only [cost,trivial,Law.KL,sub_self,Law.E_const]

def refineBy (b : ∀ z : Z, Obs (o.post z) T) : Obs p (Z × T) where
  q := o.q.joint fun z => (b z).q
  post := fun zt => (b zt.1).post zt.2
  mix := by
    apply Law.ext_E
    intro f
    rw [Law.E_bind,Law.E_joint]
    simp only [avg]

lemma cost_refine (b : ∀ z : Z, Obs (o.post z) T) :
    (o.refineBy b).cost = o.cost + o.q.E (fun z => (b z).cost) := by
  simp only [cost,refineBy,Law.E_joint]
  rw [add_comm,← Law.E_add]
  exact o.q.E_congr fun z _ => (b z).avg_kl p

lemma risk_refine (b : ∀ z : Z, Obs (o.post z) T) (f : X → ℝ) :
    (o.refineBy b).risk f = o.q.E (fun z => (b z).risk f) := by
  simp only [risk,refineBy,Law.E_joint]

lemma risk_decrease (b : ∀ z : Z, Obs (o.post z) T) (f : X → ℝ) :
    (o.refineBy b).risk f ≤ o.risk f := by
  rw [risk_refine]
  exact o.q.E_mono fun z _ => (show (b z).risk f ≤ variance (o.post z) f by
    simpa only [avg,variance] using (b z).risk_le f (fun _ => (o.post z).E f))

def reveal (p : Law X) (F : X → T) : Obs p X where
  q := p
  post := Heat.posterior p F
  mix := Law.ext_E fun f => by rw [Law.E_bind,Heat.E_posterior]

lemma reveal_cost (p : Law X) (F : X → T) :
    (reveal p F).cost = (p.push F).H := by
  simp only [cost,reveal,Law.H,Law.E_push,← Law.E_neg]
  refine p.E_congr fun x hx => ?_
  have hf := Heat.fiber_pos p F hx
  rw [Law.push_eq_prob]
  conv_rhs => rw [← (Heat.posterior p F x).E_const (-log (p.prob (fun y => F y = F x)))]
  refine (Heat.posterior p F x).E_congr fun y hy => ?_
  obtain ⟨hp,he⟩ := (Heat.posterior_pos_iff p F hx y).mp hy
  rw [Heat.posterior_apply p F hx,ite_eq_left he,log_div hp.ne' hf.ne']
  ring

omit [Fintype T] in
lemma reveal_risk (p : Law X) (F : X → T) (g : T → ℝ) :
    (reveal p F).risk (g ∘ F) = 0 := by
  apply le_antisymm _ (risk_nn _ _)
  refine (risk_le _ _ (g ∘ F)).trans ?_
  refine p.E_le_of_forall_le fun x hx => ?_
  refine (Heat.posterior p F x).E_le_of_forall_le fun y hy => ?_
  simp only [Function.comp_apply,((Heat.posterior_pos_iff p F hx y).mp hy).2,sub_self]
  norm_num

end Obs
end LogRank.SongZhang.Gram
