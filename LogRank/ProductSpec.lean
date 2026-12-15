module

public import Challenge

/-!
# Communication on groups covered by products

Subgroups are multiplied in the displayed order, with no assumption that
different factors commute or normalize one another. The number of factors
can vary with the cover index. The rank is always that of the original
matrix on the entire group.
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace LogRank

def productMatrix {G : Type} [Group G] (f : G → Bool) : Matrix G G ℝ :=
  Matrix.of fun x y => sign (f (x * y))

abbrev GroupProperty := ∀ (G : Type) [Group G], Prop

def Abelian : GroupProperty := fun G _ => ∀ x y : G, x * y = y * x

def GroupSubpower (P : GroupProperty) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [Group G] [Fintype G], P G → ∀ f : G → Bool,
      ∃ k : ℕ, Protocol (fun x y => f (x * y)) k ∧
        (k : ℝ) ≤ C * ((productMatrix f).rank : ℝ) ^ ε

/-- A cover by t left translates of ordered products of at most l subgroups
satisfying P. Only the image of a player's private map needs to be covered. -/
def ProductCover (P : GroupProperty) {X G : Type} [Group G] (a : X → G) (l t : ℕ) : Prop :=
  ∃ (u : Fin t → G) (n : Fin t → ℕ) (H : ∀ i, Fin (n i) → Subgroup G),
    (∀ i, n i ≤ l) ∧ (∀ i j, P (H i j)) ∧
    ∀ x, ∃ i, ∃ h : ∀ j, H i j, a x = u i * (List.ofFn (fun j => (h j : G))).prod

def GroupCoverSubpower (P : GroupProperty) : Prop :=
  ∀ (l : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [Group G] [Fintype G] (t : ℕ), ProductCover P (id : G → G) l t →
      ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x * y)) k ∧
        (k : ℝ) ≤ 2 * (Nat.clog 2 t : ℝ) + C * ((productMatrix f).rank : ℝ) ^ ε

def AbelianCoverSubpower : Prop := GroupCoverSubpower Abelian

/-- The two players may use unrelated covers with different sizes. -/
def GroupCoverSubpowerOn (P : GroupProperty) : Prop :=
  ∀ (l m : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G X Y : Type) [Group G] [Fintype G] (a : X → G) (b : Y → G) (t s : ℕ),
      ProductCover P a l t → ProductCover P b m s →
      ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (a x * b y)) k ∧
        (k : ℝ) ≤ (Nat.clog 2 t : ℝ) + (Nat.clog 2 s : ℝ) +
          C * ((productMatrix f).rank : ℝ) ^ ε

end LogRank
