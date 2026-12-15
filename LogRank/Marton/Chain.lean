module
public import LogRank.Heat.Asymmetric

/-! Chain rule, conditioning and entropy of independent pairs for finite laws. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

/-- A conditional probability as a ratio of joint and marginal masses. -/
theorem fiber_push (μ : Law Ω) (F : Ω → B) (Z : Ω → C) {x : Ω}
    (hx : 0 < μ x) (z : C) :
    (posterior μ F x).push Z z =
      μ.push (fun y => (F y,Z y)) (F x,z) / μ.push F (F x) := by
  rw [push_apply,posterior,E_condition _ _ (fiber_pos μ F hx),push_apply,push_eq_prob]
  simp only [Prod.mk.injEq, ite_and]

theorem chain (μ : Law Ω) (F : Ω → B) (Z : Ω → C) :
    (μ.push (fun x => (F x,Z x))).H = (μ.push F).H + condH μ F Z := by
  rw [H,H,E_push,E_push,condH,← E_neg,← E_neg,← E_add]
  refine μ.E_congr fun x hx => ?_
  rw [surprise,fiber_push μ F Z hx,log_div
    (hx.trans_le (μ.le_push (fun y => (F y,Z y)) x)).ne'
    (hx.trans_le (μ.le_push F x)).ne']
  ring

theorem H_bind_gap (μ : Law Ω) (K : Ω → Law A) :
    μ.E (fun x => (K x).KL (μ.bind K)) = (μ.bind K).H - μ.E (fun x => (K x).H) := by
  simp only [KL,E_sub,H,E_neg,E_bind]
  ring

theorem H_bind_ge (μ : Law Ω) (K : Ω → Law A) :
    μ.E (fun x => (K x).H) ≤ (μ.bind K).H := by
  rw [← sub_nonneg,← H_bind_gap,← μ.E_const 0]
  exact μ.E_mono fun _ hx => KL_nonneg (ac_bind μ K hx)

omit [Fintype B] in
theorem bind_fiber (μ : Law Ω) (F : Ω → B) (Z : Ω → C) :
    μ.bind (fun x => (posterior μ F x).push Z) = μ.push Z := by
  apply ext_E
  intro f
  simp only [E_bind,E_push,E_posterior]

omit [Fintype B] in
theorem condH_le (μ : Law Ω) (F : Ω → B) (Z : Ω → C) :
    condH μ F Z ≤ (μ.push Z).H := by
  rw [condH_eq]
  exact (H_bind_ge μ _).trans_eq (congrArg H (bind_fiber μ F Z))

theorem H_pair (p : Law A) (q : Law B) : (p.pair q).H = p.H + q.H := by
  rw [H,H,H,E_pair]
  have h : p.E (fun x => q.E (fun y => log (p.pair q (x,y)))) =
      p.E (fun x => q.E (fun y => log (p x)+log (q y))) := by
    exact p.E_congr fun _ hx => q.E_congr fun _ hy => log_mul hx.ne' hy.ne'
  rw [h]
  simp only [E_add,E_const,neg_add]

end LogRank.Marton
