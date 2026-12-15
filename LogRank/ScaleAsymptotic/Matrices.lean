module
public import LogRank.ScaleSpec

/-!
# Literal real matrices

The protocol reports whether the entry is the second of the two allowed
values. Both the rank and the rectangle below refer to the original matrix.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAsymptotic
open Finset Matrix
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Monochromatic rectangles have two nonempty sides. Any law on the
product of the input sets is allowed. -/
def MatrixRectangle (M : Matrix X Y ℝ) (B : ℝ) : Prop :=
  ∀ μ : X × Y → ℝ, (∀ z, 0 ≤ μ z) → (∑ z, μ z) = 1 →
    ∃ (S : Finset X) (T : Finset Y) (d : ℝ),
      S.Nonempty ∧ T.Nonempty ∧ (∀ x ∈ S, ∀ y ∈ T, M x y = d) ∧
      (2:ℝ)^(-B) ≤ ∑ z ∈ S ×ˢ T, μ z

lemma of_joint {f : X → Y → Bool} {B : ℝ} (g : Bool → ℝ) (h : JointRectangle f B) :
    MatrixRectangle (Matrix.of fun x y => g (f x y)) B := by
  intro μ hμ ht
  obtain ⟨S,T,b,hmono,hprob⟩ := h μ hμ ht
  have hp := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).trans_le hprob
  refine ⟨S,T,g b,?_,?_,fun x hx y hy => congrArg g (hmono x hx y hy),hprob⟩
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hp
    simp at hp
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hp
    simp at hp

/-- The constants are uniform over both real entries, including zero. -/
theorem two_values (h : ScaleBound) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a b : ℝ, a ≠ b →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
      (∀ x y, M x y = a ∨ M x y = b) →
      (∃ n : ℕ, Protocol (fun x y => decide (M x y = b)) n ∧
        (n:ℝ) ≤ scaleRate C c M.rank) ∧ MatrixRectangle M (scaleRate C c M.rank) := by
  obtain ⟨C,c,hC,hc,h⟩ := h
  refine ⟨C,c,hC,hc,?_⟩
  intro a b hab X Y _ _ M hm
  let g (t : Bool) := if t then b else a
  let f (x : X) (y : Y) := decide (M x y = b)
  have hg : Function.Injective g := by
    rintro (_|_) (_|_) <;> simp [g,hab,Ne.symm hab]
  have he : (Matrix.of fun x y => g (f x y)) = M := by
    ext x y
    rcases hm x y with he|he <;> simp [g,f,he,hab]
  obtain ⟨hp,hr⟩ := h g hg f
  have hj := of_joint g hr
  rw [he] at hp hj
  exact ⟨hp,hj⟩

theorem zero_one (h : ScaleBound) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
      (∀ x y, M x y = 0 ∨ M x y = 1) →
      (∃ n : ℕ, Protocol (fun x y => decide (M x y = 1)) n ∧
        (n:ℝ) ≤ scaleRate C c M.rank) ∧ MatrixRectangle M (scaleRate C c M.rank) := by
  obtain ⟨C,c,hC,hc,hm⟩ := two_values h
  exact ⟨C,c,hC,hc,hm 0 1 zero_ne_one⟩

theorem sign_bound (h : ScaleBound) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
      (∀ x y, M x y = -1 ∨ M x y = 1) →
      (∃ n : ℕ, Protocol (fun x y => decide (M x y = 1)) n ∧
        (n:ℝ) ≤ scaleRate C c M.rank) ∧ MatrixRectangle M (scaleRate C c M.rank) := by
  obtain ⟨C,c,hC,hc,hm⟩ := two_values h
  exact ⟨C,c,hC,hc,hm (-1) 1 (by norm_num)⟩

end LogRank.ScaleAsymptotic
