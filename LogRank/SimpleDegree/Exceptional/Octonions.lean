module
public import LogRank.SimpleDegree.Exceptional.Dual

/-! An explicit special linear subgroup of the split octonion automorphism group. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


/-- The two three-vector slots carry contragredient actions. -/
def octAction : SL(3,F) →* Oct F ≃ₗ[F] Oct F where
  toFun g := (LinearEquiv.refl F F).prodCongr
    ((LinearEquiv.refl F F).prodCongr ((act g).prodCongr (act (dual g))))
  map_one' := by
    apply LinearEquiv.ext
    rintro ⟨a,b,u,v⟩
    change (a,b,act (1 : SL(3,F)) u,act (dual (1 : SL(3,F))) v) = (a,b,u,v)
    simp only [act,map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    rintro ⟨a,b,u,v⟩
    change (a,b,act (g*h) u,act (dual (g*h)) v) =
      (a,b,act g (act h u),act (dual g) (act (dual h) v))
    simp only [act,map_mul,mul_apply_eq_comp]

lemma oct_action (g : SL(3,F)) (a b : F) (u v : Fin 3 → F) :
    octAction g (a,b,u,v) = (a,b,act g u,act (dual g) v) := rfl

lemma oct_action_injective :
    Function.Injective (octAction (F := F)) := by
  intro g h he
  apply Matrix.SpecialLinearGroup.toLin'_injective
  apply LinearEquiv.ext
  intro u
  exact congrArg (fun k : Oct F ≃ₗ[F] Oct F => (k (0,0,u,0)).2.2.1) he

lemma oct_mul_action (g : SL(3,F)) (x y : Oct F) :
    octMul (octAction g x) (octAction g y) = octAction g (octMul x y) := by
  rcases x with ⟨a,b,u,v⟩
  rcases y with ⟨c,d,w,z⟩
  simp only [oct_action,octMul,preserve_pair,preserve_pair',dual_dual,
    preserve_cross,map_add,map_sub,map_smul]

lemma oct_norm_action (g : SL(3,F)) (x : Oct F) :
    octNorm (octAction g x) = octNorm x := by
  rcases x with ⟨a,b,u,v⟩
  simp only [oct_action,octNorm,preserve_pair]

lemma oct_trace_action (g : SL(3,F)) (x : Oct F) :
    octTrace (octAction g x) = octTrace x := rfl

lemma oct_conj_action (g : SL(3,F)) (x : Oct F) :
    octConj (octAction g x) = octAction g (octConj x) := by
  rcases x with ⟨a,b,u,v⟩
  simp only [oct_action,octConj,map_neg]

def slToG2 : SL(3,F) →* splitG2 F :=
  octAction.codRestrict (splitG2 F)
    (fun g x y => (oct_mul_action g x y).symm)

theorem slToG2_injective : Function.Injective (slToG2 (F := F)) :=
  fun _ _ h => oct_action_injective (congrArg Subtype.val h)

end LogRank.Exceptional
