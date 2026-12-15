module
public import LogRank.ParkSamples.Grid

/-! Conditional convolutions on the two observed pair sums. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Grid

variable (p q r s : Law G)

def out (x : Four G) := given p q x.1 ⊛ given r s x.2

lemma law_B {x : Four G} (hx : 0 < grid p q r s x) :
    (posterior (grid p q r s) pairSums x).push B = out p q r s x := by
  unfold grid pairSums
  rw [posterior_pair _ _ total total hx]
  exact push_sum _ _ Prod.fst Prod.fst

omit [Fintype G] in
lemma B_add_A (hb : ∀ x : G, x+x=0) (x : Four G) : B x + A x = C x := by
  unfold B A total C
  rw [show x.1.1+x.2.1+(x.1.1+x.1.2) =
    x.1.2+x.2.1+(x.1.1+x.1.1) by abel,hb,add_zero]

lemma law_C (hb : ∀ x : G, x+x=0) {x : Four G} (hx : 0 < grid p q r s x) :
    (posterior (grid p q r s) pairSums x).push C = (out p q r s x).shift (A x) := by
  rw [← law_B p q r s hx,shift,push_comp]
  apply ext_E
  intro f
  rw [E_push,E_push]
  refine E_congr _ (fun y hy => ?_)
  have h := (posterior_pos_iff _ _ hx _).mp hy
  have hA : A y = A x := congrArg Prod.fst h.2
  exact congrArg f <| (B_add_A hb y).symm.trans (congrArg (B y + ·) hA)

lemma entropy_shift (a : G) : (p.shift a).H = p.H :=
  H_of_inj p (f := (· + a)) (fun _ _ he => add_right_cancel he)

lemma conv_shift (a : G) : p ⊛ q.shift a = (p ⊛ q).shift a := by
  apply ext_E
  intro f
  simp only [E_shift,E_conv,add_assoc]

lemma info_B :
    condH (grid p q r s) pairSums B =
      (grid p q r s).E (fun x => (out p q r s x).H) := by
  rw [condH_eq]
  exact E_congr _ fun _ hx => congrArg H (law_B p q r s hx)

lemma info_C (hb : ∀ x : G, x+x=0) :
    condH (grid p q r s) pairSums C =
      (grid p q r s).E (fun x => (out p q r s x).H) := by
  rw [condH_eq]
  exact E_congr _ fun _ hx =>
    (congrArg H (law_C p q r s hb hx)).trans (entropy_shift _ _)

end Grid

end LogRank.Park
