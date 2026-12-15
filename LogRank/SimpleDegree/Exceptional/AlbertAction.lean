module
public import LogRank.SimpleDegree.Exceptional.AlbertModel
public import LogRank.SimpleDegree.Exceptional.Octonions

/-! Action on the octonion entries of the cubic. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


def albertAction : SL(3,F) →* Albert F ≃ₗ[F] Albert F where
  toFun g := (LinearEquiv.refl F (F × F × F)).prodCongr
    ((octAction g).prodCongr ((octAction g).prodCongr (octAction g)))
  map_one' := by
    apply LinearEquiv.ext
    rintro ⟨a,X,Y,Z⟩
    change (a,octAction (1 : SL(3,F)) X,octAction (1 : SL(3,F)) Y,
      octAction (1 : SL(3,F)) Z) = (a,X,Y,Z)
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    rintro ⟨a,X,Y,Z⟩
    change (a,octAction (g*h) X,octAction (g*h) Y,octAction (g*h) Z) =
      (a,octAction g (octAction h X),octAction g (octAction h Y),octAction g (octAction h Z))
    rw [map_mul]
    rfl

lemma albert_action (g : SL(3,F)) (a : F × F × F) (X Y Z : Oct F) :
    albertAction g (a,X,Y,Z) = (a,octAction g X,octAction g Y,octAction g Z) := rfl

lemma albert_action_injective :
    Function.Injective (albertAction (F := F)) := by
  intro g h he
  apply oct_action_injective
  apply LinearEquiv.ext
  intro X
  exact congrArg (fun k : Albert F ≃ₗ[F] Albert F => (k (0,X,0,0)).2.1) he

lemma oct_pair_action (g : SL(3,F)) (X Y : Oct F) :
    octPair (octAction g X) (octAction g Y) = octPair X Y := by
  simp only [octPair,← map_add,oct_norm_action]

lemma albert_pair_action (g : SL(3,F)) (x y : Albert F) :
    albertPair (albertAction g x) (albertAction g y) = albertPair x y := by
  rcases x with ⟨⟨a,b,c⟩,X,Y,Z⟩
  rcases y with ⟨⟨d,e,f⟩,U,V,W⟩
  simp only [albert_action,albertPair,oct_pair_action]

lemma cube_action (g : SL(3,F)) (x : Albert F) :
    cubic (albertAction g x) = cubic x := by
  rcases x with ⟨⟨a,b,c⟩,X,Y,Z⟩
  simp only [albert_action,cubic,oct_norm_action,oct_mul_action,oct_trace_action]

lemma sharp_action (g : SL(3,F)) (x : Albert F) :
    sharp (albertAction g x) = albertAction g (sharp x) := by
  rcases x with ⟨⟨a,b,c⟩,X,Y,Z⟩
  simp only [albert_action,sharp,oct_norm_action,oct_mul_action,oct_conj_action,map_sub,map_smul]

lemma derivative_action (g : SL(3,F)) (x y : Albert F) :
    cubicDerivative (albertAction g x) (albertAction g y) = cubicDerivative x y := by
  rw [cubicDerivative,sharp_action,albert_pair_action]
  rfl

lemma albert_action_e6 (g : SL(3,F)) : albertAction g ∈ splitE6 F :=
  ⟨cube_action g,derivative_action g⟩

lemma albert_action_f4 (g : SL(3,F)) : albertAction g ∈ splitF4 F := by
  refine ⟨albert_action_e6 g,?_⟩
  change albertAction g albertUnit = albertUnit
  rw [albertUnit,albert_action,map_zero]

def slToE6 : SL(3,F) →* splitE6 F := albertAction.codRestrict _ albert_action_e6
def slToF4 : SL(3,F) →* splitF4 F := albertAction.codRestrict _ albert_action_f4

theorem slToE6_injective : Function.Injective (slToE6 (F := F)) :=
  fun _ _ h => albert_action_injective (congrArg Subtype.val h)

theorem slToF4_injective : Function.Injective (slToF4 (F := F)) :=
  fun _ _ h => albert_action_injective (congrArg Subtype.val h)

end LogRank.Exceptional
