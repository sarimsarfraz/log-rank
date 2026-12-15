module
public import LogRank.PPTMirror.Loss
public import LogRank.PPTTable.Main
public import LogRank.PPTMessage.Operations

/-! One state works for all tensor decompositions of a positive definite state. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

open LogRank.PPT.Dual

variable {G : State X} {T : Mat (I × J)}

lemma certified (hG : G.A.PosDef) (e : (I × J) × K ≃ X) (ht : Test T)
    {s : ℝ} (hs : 0 < s) :
    Certificate (fun z => loss G e T (edge G z)) (-(conditional G e/s + s/2)) := by
  have h := (square e hG).certificate ht hs
  exact h.mono (fun z _ => (deviation_eq G e T z).symm.le)
    (by rw [neg_add,← neg_div]; exact le_rfl)

theorem positive (hG : G.A.PosDef) : ∃ R, Reflects G R := by
  obtain ⟨M,hM,h⟩ := simultaneous (fixed G) (convex G) (compact G) (edge G) (edge_mem hG)
  let R : State (X × X) := ⟨M,hM.1.1,hM.1.2⟩
  refine ⟨R,hM.2.1,hM.2.2,?_⟩
  intro I J K _ _ _ _ _ _ e T ht
  have up (U : Mat (I × J)) (hu : Test U) :
      loss G e U M ≤ Real.sqrt (2 * conditional G e) := by
    apply Table.optimize (nonneg_pd e hG)
    intro s hs
    apply sub_nonpos.mp
    apply h _ ((continuous_loss G e U).sub continuous_const) (convex_loss G e U _)
    have hc := (certified hG e hu hs).shift (conditional G e/s + s/2)
    rwa [neg_add_cancel] at hc
  change |loss G e T M| ≤ _
  have lo := up _ ht.neg
  rw [loss_neg] at lo
  exact abs_le.mpr ⟨neg_le.mp lo,up _ ht⟩

end LogRank.PPT.Mirror
