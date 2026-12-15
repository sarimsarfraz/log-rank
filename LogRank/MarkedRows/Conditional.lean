module
public import LogRank.MarkedRows.Spec
public import LogRank.Heat.Pinsker

/-!
# Finite conditional entropy and the two-coordinate drop

All posterior identities are restricted to positive-mass samples.
The observation type can be arbitrary. The observed letters and
sample space use ordinary finite laws.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat Finset Real
open Stretched (prob_cond_mul)
open scoped Classical

variable {Ω B C A A' : Type} [Fintype Ω] [Fintype A] [Fintype A']
  (μ : Law Ω) (F : Ω → B) (Z : Ω → A) (W : Ω → A')

lemma posterior_equiv (G : Ω → C) (h : ∀ x y, F x = F y ↔ G x = G y) (x : Ω) :
    posterior μ F x = posterior μ G x := by
  unfold posterior
  rw [show (fun y => F y = F x) = (fun y => G y = G x) from
    funext fun y => propext (h y x)]

lemma condH_equiv (G : Ω → C) (h : ∀ x y, F x = F y ↔ G x = G y) :
    condH μ F Z = condH μ G Z := by
  rw [condH_eq,condH_eq]
  exact μ.E_congr fun x _ => by rw [posterior_equiv μ F G h]

lemma posterior_factor {x : Ω} (hx : 0 < μ x) :
    (posterior μ F x).push (fun y => (Z y,W y)) (Z x,W x) =
      (posterior μ F x).push Z (Z x) *
      (posterior μ (fun y => (F y,Z y)) x).push W (W x) := by
  simp only [push_eq_prob,posterior,Prod.mk.injEq]
  apply mul_left_cancel₀ (fiber_pos μ F hx).ne'
  rw [← mul_assoc,prob_cond_mul,prob_cond_mul,prob_cond_mul]
  simp only [and_assoc]

lemma condH_pair :
    condH μ F (fun y => (Z y,W y)) =
      condH μ F Z + condH μ (fun y => (F y,Z y)) W := by
  rw [condH,condH,condH,← E_add]
  refine μ.E_congr fun x hx => ?_
  rw [surprise,posterior_factor μ F Z W hx,
    log_mul (observation_pos μ F Z hx).ne'
      (observation_pos μ (fun y => (F y,Z y)) W hx).ne',neg_add]
  rfl

/-- ℓ¹ distance from the product of the two marginals. -/
def dependence : ℝ :=
  ∑ z : A × A', |(μ.push (fun y => (Z y,W y))) z - μ.push Z z.1 * μ.push W z.2|

theorem dependence_sq :
    dependence μ Z W ^ 2 ≤ 4 * ((μ.push Z).H + (μ.push W).H -
      (μ.push (fun y => (Z y,W y))).H) := by
  let P := μ.push (fun y => (Z y,W y))
  let Q := (μ.push Z).joint fun _ => μ.push W
  have hac : P.AC Q := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (push_pos_iff _ _ _).mp hz
    exact mul_pos (hy.trans_le (μ.le_push Z y)) (hy.trans_le (μ.le_push W y))
  have hp : dependence μ Z W ^ 2 ≤ 4 * P.KL Q :=
    pinsker P Q P.nn Q.nn P.total Q.total hac
  have hq : P.E (fun z => log (Q z)) =
      (μ.push Z).E (fun z => log (μ.push Z z)) +
        (μ.push W).E (fun z => log (μ.push W z)) := by
    unfold P
    rw [E_push,E_push,E_push,← E_add]
    exact μ.E_congr fun y hy => log_mul (hy.trans_le (μ.le_push Z y)).ne'
      (hy.trans_le (μ.le_push W y)).ne'
  refine hp.trans_eq ?_
  rw [KL,E_sub,hq,H,H,H]
  unfold P
  ring

theorem dependence_drop :
    (μ.E fun x => dependence (posterior μ F x) Z W)^2 ≤
      4 * (condH μ F W - condH μ (fun y => (F y,Z y)) W) := by
  have h := (μ.sq_E_le _).trans (μ.E_mono fun x _ => dependence_sq (posterior μ F x) Z W)
  rw [E_mul_left,E_sub,E_add,← condH_eq,← condH_eq,← condH_eq,condH_pair] at h
  exact h.trans_eq (by ring)

end LogRank.MarkedRows
