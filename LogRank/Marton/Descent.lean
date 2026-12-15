module
public import LogRank.Marton.Lines
public import LogRank.Marton.Square

/-! Five competitors force every minimizing pair to have distance zero. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {p x y : Law G}

/-- The two variables are conditioned on the same total and diagonal.
The crossed-sum inequality bounds the mean sum entropy on those fibers. -/
theorem Optimal.end_bound (ho : Optimal p x y) (hb : ∀ i : G, i+i = 0) :
    10*d x y ≤
      10 * (8*(x ⊛ y).H + 2*((x ⊛ x).H+(y ⊛ y).H) -
        3*(x ⊛ y ⊛ (x ⊛ y)).H - 3*mixed x y y x) +
        d x y + (x ⊛ y).H - mixed x y y x + ((x ⊛ x).H+(y ⊛ y).H) := by
  let μ := quad x y y x
  let F := fun t : Grid G => (total t,corner t)
  have h₁ := chain μ F side
  have h₂ := chain μ F col
  have h₃ := bsg hb μ total side col F (fun a b => by simp only [F,corner_eq hb])
  have h₄ := ho.test μ F side col
  dsimp only [μ,F] at h₁ h₂ h₃ h₄
  rw [H_triple_side hb,H_total_corner] at h₁
  rw [H_triple_col hb,H_total_corner] at h₂
  rw [H_total_corner,H_total_side,H_total_col,push_total,conv_comm y x] at h₃
  rw [score,push_side,push_col] at h₄
  linarith only [h₁,h₂,h₃,h₄,d_conv_two p x y]

theorem Optimal.zero (ho : Optimal p x y) (hb : ∀ i : G, i+i = 0) : d x y = 0 := by
  have h₁ := ho (x ⊛ y) (x ⊛ y)
  have h₂ := ho.rows y x
  have h₃ := ho (x ⊛ x) (y ⊛ y)
  have h₄ := ho.rows x y
  have h₅ := ho.end_bound hb
  have h₆ := d_conv_two p x y
  have h₇ := d_conv p x x
  have h₈ := d_conv p y y
  rw [conv_comm y x] at h₂
  rw [mixed_diag hb x y y x] at h₄
  refine le_antisymm ?_ (d_nn x y)
  unfold score at h₁ h₃
  unfold d at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
  rw [conv_interchange x y x y] at h₃
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end LogRank.Marton
