module
public import LogRank.SectionSpec

/-!
# Section bounds for covers and finite output sets

The cover hypotheses bound the simple sections of the individual factors
in each product. The ambient group may have arbitrary simple sections.
-/
@[expose] public section
noncomputable section
namespace LogRank
open scoped Classical

def SectionCoverTwoThirdsOn : Prop :=
  ∀ B : ℝ, 1 ≤ B →
    ∀ (G X Y : Type) [Group G] [Fintype G] (a : X → G) (b : Y → G) (l m t s : ℕ),
      ProductCover (fun T _ => Sections.Small T B) a l t →
      ProductCover (fun T _ => Sections.Small T B) b m s →
      ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (a x * b y)) k ∧
        (k:ℝ) ≤ (Nat.clog 2 t:ℝ) + (Nat.clog 2 s:ℝ) +
          max (B^218) (twoThirdsCost ((productMatrix f).rank ^ (2 * (l + m))))

def SectionCoverTwoThirds : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∀ (G : Type) [Group G] [Fintype G] (l t : ℕ),
    ProductCover (fun T _ => Sections.Small T B) (id : G → G) l t →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x * y)) k ∧
      (k:ℝ) ≤ 2 * (Nat.clog 2 t:ℝ) +
        max (B^218) (twoThirdsCost ((productMatrix f).rank ^ (4 * l)))

def SectionComplexTwoThirds : Prop :=
  ∀ (b : ℕ) (G : Type) [Group G] [Fintype G] (B : ℝ), 1 ≤ B → Sections.Small G B →
    ∀ f : G → ℂ, (Finset.univ.image f).card ≤ b →
      ∃ k : ℕ, ValueProtocol (fun x y => f (x*y)) k ∧
        (k:ℝ) ≤ max ((b:ℝ) * B^218)
          (twoThirdsValueCost b (Matrix.of fun x y => f (x*y)).rank)

def SectionRealTwoThirds : Prop :=
  ∀ (b : ℕ) (G : Type) [Group G] [Fintype G] (B : ℝ), 1 ≤ B → Sections.Small G B →
    ∀ f : G → ℝ, (Finset.univ.image f).card ≤ b →
      ∃ k : ℕ, ValueProtocol (fun x y => f (x*y)) k ∧
        (k:ℝ) ≤ max ((b:ℝ) * B^218)
          (twoThirdsValueCost b (Matrix.of fun x y => f (x*y)).rank)

end LogRank
