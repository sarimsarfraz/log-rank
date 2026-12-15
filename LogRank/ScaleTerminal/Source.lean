module
public import LogRank.ScaleTerminal.Retained

/-! Encoding the active expression and the recorded maps in a common pool.
The active last variable is treated as one more low slot. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


structure Source (X Z : Type) (p : ℕ) where
  chart : Chart X Z p
  h : X → chart.H → ℝ

namespace Source
variable {X Z : Type} {p : ℕ} (S : Source X Z p) (T : Tape X Z p)

def pool : Pool X where
  L := Option (Option T.D)
  fl := inferInstance
  U := fun
    | none => S.chart.H
    | some none => S.chart.U
    | some (some i) => (T.entry i).U
  fu := by
    rintro (_|(_|i))
    · exact S.chart.fh
    · exact S.chart.fu
    · exact (T.entry i).fu
  u := by
    rintro (_|(_|i))
    · exact S.h
    · exact S.chart.u
    · exact (T.entry i).u

def low : Option (Fin p) → (S.pool T).L
  | none => none
  | some _ => some none

def reorder :
    ((∀ i, (S.pool T).U (S.low T i)) × Unit) ≃ (Word S.chart.U p × S.chart.H) :=
  ((Equiv.prodUnique _ Unit).trans Equiv.piOptionEquivProd).trans (Equiv.prodComm _ _)

def active : Entry (S.pool T) Z where
  I := Option (Fin p)
  fi := inferInstance
  di := inferInstance
  H := Unit
  fh := inferInstance
  label := S.low T
  A := canonical S.chart.A * push (S.reorder T)

def index (i : T.D) : (S.pool T).L := some (some i)

def recorded (i : T.D) : Entry (S.pool T) Z where
  I := Fin p
  fi := inferInstance
  di := inferInstance
  H := (T.entry i).H
  fh := (T.entry i).fh
  label _ := S.index T i
  A := canonical (T.entry i).A

def entries : Option T.D → Entry (S.pool T) Z
  | none => S.active T
  | some i => S.recorded T i

def point : (S.active T).H → ℝ := fun _ => 1

lemma point_unit : vnorm (S.point T) ≤ 1 := by
  change vnorm (fun _ : Unit => (1:ℝ)) ≤ 1
  simp [vnorm,dotProduct]

lemma reorder_word (x : X) :
    push (S.reorder T) *ᵥ prodVec ((S.active T).word x) (S.point T) =
      prodVec (power p (S.chart.u x)) (S.h x) := by
  funext z
  rw [push_apply]
  let y := (S.reorder T).symm z
  change (∏ i : Option (Fin p), (S.pool T).u (S.low T i) x (y.1 i)) * 1 =
    (∏ j : Fin p, S.chart.u x (z.1 j)) * S.h x z.2
  rw [mul_one,Fintype.prod_option,mul_comm]
  rfl

lemma active_apply (x : X) :
    (S.active T).apply (S.point T) x = S.chart.map x *ᵥ S.h x := by
  change (canonical S.chart.A * push (S.reorder T)) *ᵥ
    prodVec ((S.active T).word x) (S.point T) = atPower S.chart.A _ *ᵥ _
  rw [← mulVec_mulVec,reorder_word,← slice_apply]
  exact congrArg (· *ᵥ S.h x) (canonical_power S.chart.A (S.chart.u x))

lemma recorded_apply (i : T.D) (v : (T.entry i).H → ℝ) (x : X) :
    (S.recorded T i).apply v x = (T.entry i).map x *ᵥ v := by
  change canonical (T.entry i).A *ᵥ prodVec (power p ((T.entry i).u x)) v = _
  rw [← slice_apply]
  exact congrArg (· *ᵥ v) (canonical_power (T.entry i).A ((T.entry i).u x))

end Source
end LogRank.ScaleTerminal
