module
public import LogRank.ScaleBridge.Complete
public import LogRank.ProductSpec
public import LogRank.Fourier

/-! Rank alone controls multiplication matrices of arbitrary finite groups. -/
@[expose] public section
noncomputable section
namespace LogRank

/-- No restriction on the group or on the representation degrees.
This specializes the arbitrary-matrix theorem to the full product matrix. -/
theorem all_groups_subpower :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (G : Type) [Group G] [Fintype G] (f : G → Bool),
        ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
          (k:ℝ) ≤ C * ((productMatrix f).rank:ℝ)^ε := by
  intro ε hε
  obtain ⟨C,hc,h⟩ := general_subpower ε hε
  exact ⟨C,hc,fun _ _ _ f => h sign sign_injective (fun x y => f (x*y))⟩

/-- The rank may also be that of the restricted matrix itself, including
when the two private input sets have different sizes. -/
theorem all_products_subpower :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (G X Y : Type) [Group G] [Fintype X] [Fintype Y]
        (a : X → G) (b : Y → G) (f : G → Bool),
        ∃ k : ℕ, Protocol (fun x y => f (a x*b y)) k ∧
          (k:ℝ) ≤ C * ((Matrix.of fun x y => sign (f (a x*b y))).rank:ℝ)^ε := by
  intro ε hε
  obtain ⟨C,hc,h⟩ := general_subpower ε hε
  exact ⟨C,hc,fun _ _ _ _ _ _ a b f => h sign sign_injective (fun x y => f (a x*b y))⟩

end LogRank
