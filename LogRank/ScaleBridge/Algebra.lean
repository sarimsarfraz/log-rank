module
public import LogRank.ScaleBridge.Subpower
public import LogRank.ScaleAlgebra.Main

/-! The independent tensor-square theorem discharges the algebraic input. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge

theorem square_bound : SquareBound := by
  intro V W Z _ _ _ n hn A B hA hB
  exact ScaleAlgebra.nuclear_square hn hA hB

theorem scale_of_joint_model {α C : ℝ} (hα : 0 < α) (hC : 1 ≤ C)
    (h : ScaleModel.Model α C) : ScaleBound :=
  of_model square_bound h hα hC

theorem subpower_of_joint_model {α C : ℝ} (hα : 0 < α) (hC : 1 ≤ C)
    (h : ScaleModel.Model α C) : GeneralSubpower :=
  subpower (scale_of_joint_model hα hC h)

end LogRank.ScaleBridge
