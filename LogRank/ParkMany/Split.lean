module
public import LogRank.ParkMany.Channel
public import LogRank.Entropy.Lists

/-! Two independent observations of a selected summand, using the other noisy coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Many
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I]

/-- Pad the selected noise and the complementary sum to the same length.
This extra pair is independent of the tuple and all its marks. -/
def padding (Y : Law G) (n : ℕ) := (Y.walk (n-1)).pair Y

def readout (h : G) (i : I) (t : (I → G) × (G × G)) :=
  (t.1 i+t.2.1,t.1 i+((∑ j, t.1 j)-h)+t.2.2)

theorem padded_pair (Y : Law G) {n : ℕ} (hn : 0 < n) (x : G) (f : G × G → ℝ) :
    Y.E (fun a => (Y.walk (n-1)).E fun b => (padding Y n).E fun p =>
      f (x+a+p.1,x+b+p.2)) =
      ((Y.walk n).pair (Y.walk n)).E (fun y => f (x+y.1,x+y.2)) := by
  have hw : Y.walk n = Y ⊛ Y.walk (n-1) := by
    rw [← walk_succ,Nat.sub_add_cancel hn]
  have he : (Y.walk n).pair (Y.walk n) =
      (Y ⊛ Y.walk (n-1)).pair (Y.walk (n-1) ⊛ Y) := by
    rw [conv_comm (Y.walk _),← hw]
  rw [he]
  simp only [padding,E_pair,E_conv,add_assoc]
  exact Y.E_congr fun _ _ => E_comm _ _ _

theorem readout_law (hb : ∀ a : G, a+a=0) (Y : Law G) {x : I → G} {h : G}
    (hx : ∑ i, x i = h) (i : I) (f : G × G → ℝ) :
    (Y.samples I).E (fun z => (padding Y (Fintype.card I)).E (fun p =>
      f (readout h i (x+z,p)))) =
      ((Y.walk (Fintype.card I)).pair (Y.walk (Fintype.card I))).E
        (fun y => f (x i+y.1,x i+y.2)) := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  let g (a b : G) := (padding Y (Fintype.card I)).E
    (fun p => f (x i+a+p.1,x i+a+b+p.2))
  have h₁ : (Y.samples I).E (fun z => g (z i) (∑ j, z j)) =
      Y.E (fun a => (Y.walk (Fintype.card I-1)).E (fun b => g a (a+b))) :=
    Y.iid_joint _ I rfl i g
  simp only [readout,Pi.add_apply,sum_add_distrib,hx,add_sub_cancel_left]
  refine h₁.trans (Eq.trans ?_ (padded_pair Y hn (x i) f))
  refine Y.E_congr fun a _ => (Y.walk _).E_congr fun b _ => ?_
  unfold g
  rw [← add_assoc,add_assoc (x i) a a,hb,add_zero]

variable {μ : Law (I → G)} {h : G}

theorem Fixed.readout (hm : Fixed μ h) (hb : ∀ a : G, a+a=0) (Y : Law G) (i : I) :
    condH (μ.pair (Y.samples I)) mark (fun t => t.1 i) ≤
      Two.loss (coord μ i) (Y.walk (Fintype.card I)) := by
  let P := padding Y (Fintype.card I)
  let ν := μ.pair (Y.samples I)
  let Z := fun t : ((I → G) × (I → G)) × (G × G) => Many.readout h i (mark t.1,t.2)
  let A := fun t : ((I → G) × (I → G)) × (G × G) => t.1.1 i
  have he : condH ν mark (fun t => t.1 i) ≤ condH (ν.pair P) Z A := by
    rw [← condH_fst ν P mark id (fun t => t.1 i)]
    exact condH_mono _ (fun _ _ _ _ h' => congrArg (Many.readout h i) h') _
  refine he.trans_eq ?_
  unfold Two.loss
  refine Two.cond_transport _ _ _ _ _ _ ?_
  apply ext_E
  intro f
  rw [E_push,E_pair ν P,E_push,E_pair (coord μ i),coord,E_push,E_pair μ]
  refine μ.E_congr fun x hx => ?_
  exact readout_law hb Y (hm x hx) i (fun y => f (y,x i))

theorem Fixed.residual_le (hm : Fixed μ h) (hb : ∀ a : G, a+a=0) (Y : Law G) :
    residual μ Y ≤ ∑ i, Two.loss (coord μ i) (Y.walk (Fintype.card I)) :=
  (cond_le _ mark Prod.fst).trans (sum_le_sum fun i _ => hm.readout hb Y i)

end LogRank.Park.Many
