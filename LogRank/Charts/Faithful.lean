module
public import LogRank.Charts.Active

/-! Factoring the sign function through a faithful unitary image. -/
@[expose] public section
noncomputable section
namespace LogRank.Charts
open Finset Matrix Module
open scoped Classical

open GroupEntropy GroupEntropy.Table
open scoped ComplexConjugate

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] (U : URep G ι)

abbrev Image := U.mat.toHomUnits.range

abbrev project : G →* Image U := U.mat.toHomUnits.rangeRestrict

theorem surjective : Function.Surjective (project U) := MonoidHom.rangeRestrict_surjective _

def faithful : URep (Image U) ι where
  mat := (Units.coeHom _).comp (Image U).subtype
  inv g := by
    obtain ⟨t,rfl⟩ := surjective U g
    rw [← map_inv]
    exact U.inv t

theorem injective : Function.Injective (faithful U).mat :=
  fun _ _ h => Subtype.ext (Units.ext h)

lemma descends {u : G → ℂ} (h : u ∈ entries U.mat) {x y : G}
    (he : project U x = project U y) : u x = u y := by
  induction h using Submodule.span_induction with
  | mem _ hp =>
    rcases hp with ⟨p,rfl⟩
    exact congrArg (fun w => (faithful U).mat w p.1 p.2) he
  | zero => rfl
  | add _ _ _ _ hi hj => exact congrArg₂ (· + ·) hi hj
  | smul r _ _ hi => exact congrArg (r • ·) hi

lemma descend (f : G → Bool) (h : value f ∈ entries U.mat) :
    ∃ F : Image U → Bool, f = F ∘ project U ∧ value F ∈ entries (faithful U).mat := by
  choose t ht using surjective U
  refine ⟨f ∘ t,funext fun x => sign_injective (Complex.ofReal_injective
    (descends U h (ht (project U x)).symm)),?_⟩
  have he : (U.mat ∘ t) = ((faithful U).mat : Image U → Matrix ι ι ℂ) := by
    exact funext fun x => congrArg (faithful U).mat (ht x)
  have h' := compose h t
  rw [he] at h'
  exact h'

variable [Fintype G]

/-- The full multiplication matrix, including all of its rows and columns,
factors through a finite faithful representation with degree at most its rank. -/
theorem factor_of_table {A : Type} [Fintype A] (T : Table G A) (f : G → Bool) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P) (κ : Type) (_ : Fintype κ)
      (_ : DecidableEq κ) (_ : Nonempty κ) (ρ : URep P κ) (p : G →* P) (F : P → Bool),
      Function.Injective ρ.mat ∧ Function.Surjective p ∧ f = F ∘ p ∧
        value F ∈ entries ρ.mat ∧ Fintype.card κ ≤ (productMatrix f).rank := by
  let V := model T f
  let _ : Finite (Image V) := Finite.of_surjective _ (surjective V)
  let _ := Fintype.ofFinite (Image V)
  have ha : (T.active (value f)).Nonempty := by
    by_contra! he
    have h := T.magnitude_one f
    rw [T.magnitude_active,he,sum_empty] at h
    norm_num at h
  obtain ⟨a,ha⟩ := ha
  let _ : Nonempty (Indices T f) := ⟨⟨⟨a,ha⟩,⟨0,T.pos a⟩⟩⟩
  obtain ⟨F,hf,hF⟩ := descend V f (in_model T f)
  exact ⟨Image V,inferInstance,inferInstance,Indices T f,inferInstance,inferInstance,
    inferInstance,faithful V,project V,F,injective V,surjective V,hf,hF,degree T f⟩

theorem factor (f : G → Bool) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P) (κ : Type) (_ : Fintype κ)
      (_ : DecidableEq κ) (_ : Nonempty κ) (ρ : URep P κ) (p : G →* P) (F : P → Bool),
      Function.Injective ρ.mat ∧ Function.Surjective p ∧ f = F ∘ p ∧
        value F ∈ entries ρ.mat ∧ Fintype.card κ ≤ (productMatrix f).rank :=
  factor_of_table (unitaryTable G) f

end LogRank.Charts
