module
public import Challenge

/-!
# Mixed AND evaluation with real coefficient matrices

The monomial attached to a label a is present at Z exactly when
all coordinates of T a lie in Z. Empty supports give constant terms.
The labels need not have distinct supports.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset
open scoped Classical


variable {I X Y A : Type} [DecidableEq I]

def Covered (K : Finset A) (T : A → Finset I) (Z : Finset I) (B : ℕ) : Prop :=
  ∃ U ⊆ K, U.card ≤ B ∧ Z ⊆ U.biUnion T

def Slice (P : X → Finset I) (Q : Y → Finset I) (F : Finset I → X → Y → Bool)
    (c : ℕ) (Z : Finset I) : Prop :=
  ∃ g, Protocol g c ∧ ∀ x y, Z ⊆ P x → Z ⊆ Q y → g x y = F Z x y

def Mixed : Prop :=
  ∀ {I X Y A : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (K : Finset A) (T : A → Finset I) (H : A → X → Y → ℝ)
    (P : X → Finset I) (Q : Y → Finset I) (F : Finset I → X → Y → Bool)
    (R c : ℕ), K.card ≤ R → (∑ a ∈ K, (Matrix.of (H a)).rank) ≤ R →
    (∀ Z x y, Z ⊆ P x → Z ⊆ Q y → sign (F Z x y) =
      ∑ a ∈ K, if T a ⊆ Z then H a x y else 0) →
    (∀ Z, Covered K T Z (10^20*(Nat.clog 2 (2+R))^8) → Slice P Q F c Z) →
    Protocol (fun x y => F (P x ∩ Q y) x y) (10^30*(c+1)*(Nat.clog 2 (2+R))^8)

end LogRank.MixedAnd
