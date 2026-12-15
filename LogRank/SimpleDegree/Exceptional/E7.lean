module
public import LogRank.SimpleDegree.Exceptional.Polar
public import LogRank.SimpleDegree.Exceptional.Albert

/-! Central quotients of the automorphism group of the Freudenthal system. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


def ftAction : SL(3,F) →* Freudenthal F ≃ₗ[F] Freudenthal F where
  toFun g := (LinearEquiv.refl F F).prodCongr
    ((LinearEquiv.refl F F).prodCongr ((albertAction g).prodCongr (albertAction g)))
  map_one' := by
    apply LinearEquiv.ext
    rintro ⟨a,b,X,Y⟩
    change (a,b,albertAction (1 : SL(3,F)) X,albertAction (1 : SL(3,F)) Y) = (a,b,X,Y)
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    rintro ⟨a,b,X,Y⟩
    change (a,b,albertAction (g*h) X,albertAction (g*h) Y) =
      (a,b,albertAction g (albertAction h X),albertAction g (albertAction h Y))
    rw [map_mul]
    rfl

lemma ft_action (g : SL(3,F)) (a b : F) (X Y : Albert F) :
    ftAction g (a,b,X,Y) = (a,b,albertAction g X,albertAction g Y) := rfl

lemma ft_action_injective : Function.Injective (ftAction (F := F)) := by
  intro g h he
  apply albert_action_injective
  apply LinearEquiv.ext
  intro X
  exact congrArg (fun k : Freudenthal F ≃ₗ[F] Freudenthal F => (k (0,0,X,0)).2.2.1) he

lemma pairing_action (g : SL(3,F)) (x y : Freudenthal F) :
    pairing (ftAction g x) (ftAction g y) = pairing x y := by
  rcases x with ⟨a,b,X,Y⟩
  rcases y with ⟨c,d,U,V⟩
  simp only [ft_action,pairing,albert_pair_action]

lemma alternating_action (g : SL(3,F)) (x y : Freudenthal F) :
    alternating (ftAction g x) (ftAction g y) = alternating x y := by
  simp only [alternating,pairing_action]

lemma quartic_part_action (g : SL(3,F)) (x : Freudenthal F) :
    quarticPart (ftAction g x) = quarticPart x := by
  rcases x with ⟨a,b,X,Y⟩
  simp only [ft_action,quarticPart,cube_action,sharp_action,albert_pair_action]

lemma quartic_action (g : SL(3,F)) (x : Freudenthal F) :
    quartic (ftAction g x) = quartic x := by
  simp only [quartic,quartic_part_action,pairing_action]

lemma psi_action (g : SL(3,F)) (x y z w : Freudenthal F) :
    psi (ftAction g x) (ftAction g y) (ftAction g z) (ftAction g w) = psi x y z w := by
  simp only [psi,polarFour,pairTerm,pairing_action,← map_add,quartic_part_action]

lemma ft_action_mem (g : SL(3,F)) : ftAction g ∈ splitE7 F :=
  ⟨alternating_action g,psi_action g⟩

def slToE7 : SL(3,F) →* splitE7 F := ftAction.codRestrict _ ft_action_mem

theorem slToE7_injective : Function.Injective (slToE7 (F := F)) :=
  fun _ _ h => ft_action_injective (congrArg Subtype.val h)

lemma ft_dim : Module.finrank F (Freudenthal F) = 56 := by
  simp [Freudenthal,Albert,Oct,Module.finrank_prod]

open Real

variable [Finite F] {S ι : Type} [Group S] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem e7_central_criteria
    (p : splitE7 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitE7 F)) :
    ManySeparated S ∧ FewDifferences S :=
  linear_criteria slToE7 slToE7_injective (m := 1) (by simp)
    ft_dim (by decide) p hp hk

theorem e7_criteria :
    ManySeparated (splitE7 F) ∧ FewDifferences (splitE7 F) :=
  e7_central_criteria (MonoidHom.id _) Function.surjective_id (by simp)

theorem e7_cover
    (p : splitE7 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitE7 F))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 6272 * log (2*(Fintype.card ι:ℝ))^2 := by
  have h := linear_order slToE7 slToE7_injective (m := 1) (by simp) ft_dim p hp hk ρ hi hu
  norm_num at h
  exact h

theorem e7_order
    (ρ : splitE7 F →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (splitE7 F):ℝ) ≤ 6272 * log (2*(Fintype.card ι:ℝ))^2 :=
  e7_cover (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

end LogRank.Exceptional
