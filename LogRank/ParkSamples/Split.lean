module
public import LogRank.ParkSamples.Bridge

/-! Pointwise estimates for the four-law split, prior to symmetrization. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Grid

variable (p q r s : Law G)

def jointH := (grid p q r s).E (fun x => (out p q r s x).H)

def meanInc := (grid p q r s).E (fun x => Family.inc (out p q r s x))

lemma cross_cost :
    jointH p q r s ≤ inter (p ⊛ r) (q ⊛ s) := by
  rw [jointH,← info_B,← cond_B]
  exact condH_mono _ (fun _ _ _ _ h => congrArg total h) _

omit [Fintype G] in
lemma B_add_C (hb : ∀ x : G, x+x=0) (x : Four G) : B x + C x = A x := by
  rw [← B_add_A hb,← add_assoc,hb,zero_add]

lemma doubling_cost (hb : ∀ x : G, x+x=0) :
    meanInc p q r s ≤ 2 * (inter (p ⊛ r) (q ⊛ s) + inter (q ⊛ r) (p ⊛ s)) -
      inter (p ⊛ q) (r ⊛ s) - 3 * jointH p q r s := by
  let m := grid p q r s
  have h := bsg hb m S B C pairSums (fun x y => by
    rw [B_add_C hb,B_add_C hb]
    exact known_pair x y)
  have hf : (m.push pairSums).H = (m.push S).H + inter (p ⊛ q) (r ⊛ s) := by
    rw [H_push_eq m (known_pair (G := G)),chain]
    exact congrArg (_ + ·) (cond_A p q r s)
  have he : m.E (fun x => ((posterior m pairSums x).push B ⊛
        (posterior m pairSums x).push C).H) =
      meanInc p q r s + jointH p q r s := by
    rw [meanInc,jointH,← E_add]
    refine E_congr m fun x hx => ?_
    unfold m
    rw [law_B _ _ _ _ hx,law_C _ _ _ _ hb hx,conv_shift,entropy_shift,Family.inc,sub_add_cancel]
  rw [he,hf,chain,chain] at h
  unfold m at h
  rw [info_B,info_C _ _ _ _ hb,cond_B,cond_C] at h
  unfold jointH at h ⊢
  linarith only [h]

end Grid

end LogRank.Park
