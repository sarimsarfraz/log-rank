module
public import LogRank.SimpleDegree.Exceptional.AlbertAction
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.LinearCombination

/-! A fixed-field block for the twisted cubic model. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


abbrev fixed (σ : F →+* F) := σ.eqLocusField (RingHom.id F)

def extend (σ : F →+* F) : SL(3,fixed σ) →* SL(3,F) :=
  Matrix.SpecialLinearGroup.map (fixed σ).subtype

lemma extend_injective (σ : F →+* F) : Function.Injective (extend σ) := by
  intro g h he
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply Subtype.ext
  exact congrArg (fun m : SL(3,F) => m.val i j) he

lemma extend_dual (σ : F →+* F) (g : SL(3,fixed σ)) :
    dual (extend σ g) = extend σ (dual g) := by
  change ((extend σ g)⁻¹).transpose = _
  rw [← map_inv]
  rfl

lemma act_fixed (σ : F →+* F) (g : SL(3,fixed σ)) (u : Fin 3 → F) :
    σ ∘ act (extend σ g) u = act (extend σ g) (σ ∘ u) := by
  let A : Matrix (Fin 3) (Fin 3) F := extend σ g
  have ha : A.map σ = A := Matrix.ext fun i j => (g.val i j).property
  funext i
  change σ ((A *ᵥ u) i) = (A *ᵥ (σ ∘ u)) i
  rw [RingHom.map_mulVec,ha]

lemma oct_map_fixed (σ : F →+* F) (g : SL(3,fixed σ)) (x : Oct F) :
    octMap σ (octAction (extend σ g) x) = octAction (extend σ g) (octMap σ x) := by
  rcases x with ⟨a,b,u,v⟩
  simp only [octMap,oct_action,extend_dual,act_fixed]

lemma albert_map_fixed (σ : F →+* F) (g : SL(3,fixed σ)) (x : Albert F) :
    albertMap σ (albertAction (extend σ g) x) = albertAction (extend σ g) (albertMap σ x) := by
  rcases x with ⟨⟨a,b,c⟩,X,Y,Z⟩
  simp only [albertMap,albert_action,oct_map_fixed]

lemma twisted_mem (σ : F →+* F) (g : SL(3,fixed σ)) :
    albertAction (extend σ g) ∈ twistedE6 σ := by
  refine ⟨albert_action_e6 _,?_⟩
  intro x y
  change albertPair _ (albertMap σ (albertAction (extend σ g) y)) = _
  rw [albert_map_fixed,albert_pair_action]

def slToTwistedE6 (σ : F →+* F) : SL(3,fixed σ) →* twistedE6 σ :=
  (albertAction.comp (extend σ)).codRestrict _ (twisted_mem σ)

lemma slToTwistedE6_injective (σ : F →+* F) : Function.Injective (slToTwistedE6 σ) :=
  fun _ _ h => extend_injective σ (albert_action_injective (congrArg Subtype.val h))


/-- Two traces determine a field element, even in characteristic two. -/
theorem fixed_size [Finite F] (σ : F →+* F) (hσ : Function.Involutive σ) :
    Nat.card F ≤ Nat.card (fixed σ) ^ 2 := by
  rw [sq,← Nat.card_prod]
  by_cases hs : ∀ a, σ a = a
  · exact Nat.card_le_card_of_injective
      (fun x : F => ((⟨x,hs x⟩ : fixed σ),(0 : fixed σ)))
      (fun _ _ h => congrArg (fun p : fixed σ × fixed σ => p.1.val) h)
  obtain ⟨a,ha⟩ := not_forall.mp hs
  let tr (x : F) : fixed σ := ⟨x + σ x,by
    change σ (x + σ x) = x + σ x
    rw [map_add,hσ,add_comm]⟩
  refine Nat.card_le_card_of_injective (fun x => (tr x,tr (a*x))) ?_
  intro x y h
  have h₁ : x + σ x = y + σ y :=
    congrArg (fun p : fixed σ × fixed σ => p.1.val) h
  have h₂ : a*x + σ (a*x) = a*y + σ (a*y) :=
    congrArg (fun p : fixed σ × fixed σ => p.2.val) h
  rw [map_mul,map_mul] at h₂
  apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
  linear_combination σ a * h₁ - h₂

end LogRank.Exceptional
