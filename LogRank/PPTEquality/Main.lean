module
public import LogRank.PPTEquality.Lower
public import LogRank.PPTEquality.Upper

/-! Matching equality bounds in the finite-message model. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


/-- The constants in the simultaneous lower bounds are independent of the advantage. -/
def Lower : Prop :=
  ∀ {n a b : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J],
    1 ≤ n → Fintype.card I = 2^a → Fintype.card J = 2^b →
    ∀ (ρ : bits n → State I) (σ : bits n → State J) (T : Mat (I × J)) (γ : ℝ),
      0 < γ → γ ≤ 1/2 → Decides (fun x y => decide (x = y)) ρ σ T γ →
      1 ≤ a ∧ 1 ≤ b ∧ γ^2*(n:ℝ) ≤ 4*(a:ℝ)*b ∧ γ*√(n:ℝ) ≤ (a:ℝ)+b

theorem lower (hp : ProductBound) : Lower := by
  intro n a b I J _ _ _ _ hn ha hb ρ σ T γ hγ hγ' hd
  have hs : (fun x y : bits n => decide (x = y)) = same := by
    funext x y
    by_cases he : x = y <;> simp [same,he]
  rw [hs] at hd
  obtain ⟨ia,ib⟩ := positive_length hp hn ha hb hγ hd
  exact ⟨ia,ib,product_lower hp hn ha hb hγ hγ' hd,total_lower hp hn ha hb hγ hγ' hd⟩

theorem matching (hp : ProductBound) : Lower ∧ Upper :=
  ⟨lower hp,upper⟩

end LogRank.PPT.EqComm
