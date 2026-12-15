module
public import LogRank.RangeSpec

/-! Finite-alphabet communication and three-entry certificates from two lists of local sign changes. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Matrix Real

/-- The entries are taken from a finite real alphabet whose distinct
values differ by at least one. The vectors need no normalization
other than the displayed bounds on their squared norms. -/
def Alphabet : Prop :=
  ∀ {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
    (M : X → Y → ℝ) (S : Finset ℝ) (R : ℕ) (G : ℝ) (u : X → ι → ℝ) (v : Y → ι → ℝ),
    1 ≤ R → 1 ≤ G → (Matrix.of M).rank ≤ R →
    (∀ x y, M x y ∈ S) → (∀ a ∈ S, ∀ b ∈ S, a < b → a+1 ≤ b) →
    (∀ x, u x ⬝ᵥ u x ≤ G) → (∀ y, v y ⬝ᵥ v y ≤ G) → (∀ x y, M x y = u x ⬝ᵥ v y) →
    ∃ n : ℕ, ValueProtocol M n ∧
      (n : ℝ) ≤ 10^8 * (1+(S.card:ℝ))^5 * G * (1+log (2*(R:ℝ)))^2

variable {P Q X Y : Type} {I : X → Type} {J : Y → Type}

/-- For each opposite label the set of flipping moves is nonempty.
Containment of one such set in another forces equality. -/
def Antichain (f : P → Q → Bool) (a : X → P) (m : ∀ x, I x → P) : Prop :=
  (∀ x y, ∃ i, f (m x i) y ≠ f (a x) y) ∧
  ∀ x y z, (∀ i, f (m x i) y ≠ f (a x) y → f (m x i) z ≠ f (a x) z) →
    ∀ i, f (m x i) z ≠ f (a x) z → f (m x i) y ≠ f (a x) y

/-- Each input owns its move weights, independent of the opposite input. -/
def Balanced [∀ x, Fintype (I x)] (f : P → Q → Bool) (a : X → P) (m : ∀ x, I x → P) : Prop :=
  ∀ x, ∃ w : I x → ℝ, (∀ i, 0 < w i) ∧
    ∀ y, (∑ i, if f (m x i) y ≠ f (a x) y then w i else 0) = 1

/-- The move matrix keeps the starting point as part of the input. -/
def difference (f : P → Q → Bool) (a : X → P) (b : Y → Q)
    (m : ∀ x, I x → P) (n : ∀ y, J y → Q) (i : Σ x, I x) (j : Σ y, J y) : ℝ :=
  (LogRank.sign (f (a i.1) (b j.1)) - LogRank.sign (f (m i.1 i.2) (b j.1)) -
    LogRank.sign (f (a i.1) (n j.1 j.2)) + LogRank.sign (f (m i.1 i.2) (n j.1 j.2))) / 2

def Witness {U V : Type} (T : U → V → ℝ) (c : ℝ) : Prop :=
  (∃ i j, T i j = 2*c) ∨
  (∃ i j i' j', T i j = -c ∧ T i' j = c ∧ T i j' = c)

def Certificate : Prop :=
  ∀ {P Q X Y : Type} {I : X → Type} {J : Y → Type}
    (f : P → Q → Bool) (a : X → P) (b : Y → Q)
    (m : ∀ x, I x → P) (n : ∀ y, J y → Q),
    Antichain f a m → Antichain (flip f) b n →
    ∀ x y c,
    Witness (fun i j => difference f a b m n ⟨x,i⟩ ⟨y,j⟩) (LogRank.sign c) ↔
      f (a x) (b y) = c

/-- The actual inputs X,Y map into larger label sets P,Q.
Only the actual inputs need lists, tested against all opposite labels. -/
def ShortMoveBound : Prop :=
  ∀ {P Q X Y ι : Type} [Fintype P] [Fintype Q] [Fintype X] [Fintype Y] [Fintype ι]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (f : P → Q → Bool) (a : X → P) (b : Y → Q)
    (m : ∀ x, I x → P) (n : ∀ y, J y → Q)
    (s : P → ι → ℝ) (t : Q → ι → ℝ) (L A B : ℝ) (R : ℕ),
    1 ≤ R → (Matrix.of fun p q => LogRank.sign (f p q)).rank ≤ R →
    0 < L → 0 < A → 0 < B → (∀ p q, LogRank.sign (f p q) = L * (s p ⬝ᵥ t q)) →
    (∀ x i, (s (a x) - s (m x i)) ⬝ᵥ (s (a x) - s (m x i)) ≤ 4*A^2) →
    (∀ y j, (t (b y) - t (n y j)) ⬝ᵥ (t (b y) - t (n y j)) ≤ 4*B^2) →
    Antichain f a m → Antichain (flip f) b n →
    ∃ d : ℕ, Protocol (fun x y => f (a x) (b y)) d ∧
      (d : ℝ) ≤ 10^20 * (1 + L*A*B) * (1 + log (2*(R:ℝ)))^3

end LogRank.ShortMoves
