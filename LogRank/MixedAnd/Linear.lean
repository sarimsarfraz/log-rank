module
public import LogRank.Fractional.Completion.Pivot

/-!
# Rank accounting for activation rectangles

Sylvester's product inequality bounds a pair of strip ranks by
the sum of the ambient rank and the rank on the intersection.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset
open scoped Classical


open Fractional Matrix TwoThirds
variable {X Y A : Type} {U S : Finset X} {V T : Finset Y}

lemma rank_zero_iff (M : Matrix X Y ℝ) (S : Finset X) (T : Finset Y) :
    rankOn M S T = 0 ↔ ∀ x ∈ S, ∀ y ∈ T, M x y = 0 := by
  constructor
  · intro h x hx y hy
    obtain ⟨B,_,hb,hs⟩ := basis_exists M S T
    rw [h,card_eq_zero] at hb
    obtain ⟨c,hc⟩ := hs x hx
    simpa only [hb,sum_empty] using hc y hy
  intro h
  unfold rankOn
  have he : M.submatrix (fun x : S => x.val) (fun y : T => y.val) = 0 := by
    ext x y
    exact h _ x.property _ y.property
  rw [he,Matrix.rank_zero]

lemma rank_add (M N : Matrix X Y ℝ) (S : Finset X) (T : Finset Y) :
    rankOn (M+N) S T ≤ rankOn M S T + rankOn N S T :=
  ((Factors.full fun x : S => fun y : T => M x y).add
    (Factors.full fun x : S => fun y : T => N x y)).rank_le

lemma rank_sum (M : A → Matrix X Y ℝ) (K : Finset A) (S : Finset X) (T : Finset Y) :
    rankOn (∑ a ∈ K, M a) S T ≤ ∑ a ∈ K, rankOn (M a) S T := by
  induction K using Finset.induction_on with
  | empty => simp [rank_zero_iff]
  | @insert a K ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (rank_add _ _ _ _).trans (Nat.add_le_add le_rfl ih)

lemma rank_strips (M : Matrix X Y ℝ) (hu : U ⊆ S) (hv : V ⊆ T) :
    rankOn M U T + rankOn M S V ≤ rankOn M S T + rankOn M U V := by
  obtain ⟨J,_,hj,A,B,he⟩ := Factors.full (fun x : S => fun y : T => M x y)
  let u (x : U) : S := ⟨x.val,hu x.property⟩
  let v (y : V) : T := ⟨y.val,hv y.property⟩
  let L := Matrix.of (fun x : U => fun i => A i (u x))
  let R := Matrix.of (fun i => fun y : V => B i (v y))
  have h₁ : rankOn M U T ≤ L.rank := by
    have h : M.submatrix (fun x : U => x.val) (fun y : T => y.val) = L * Matrix.of B := by
      ext x y
      exact he (u x) y
    rw [rankOn,h]
    exact rank_mul_le_left _ _
  have h₂ : rankOn M S V ≤ R.rank := by
    have h : M.submatrix (fun x : S => x.val) (fun y : V => y.val) =
        (Matrix.of fun x i => A i x) * R := by
      ext x y
      exact he x (v y)
    rw [rankOn,h]
    exact rank_mul_le_right _ _
  have h₃ : L*R = M.submatrix (fun x : U => x.val) (fun y : V => y.val) := by
    ext x y
    exact (he (u x) (v y)).symm
  refine (Nat.add_le_add h₁ h₂).trans ((rank_mul_ge L R).trans ?_)
  rw [h₃,Nat.add_comm]
  exact Nat.add_le_add hj le_rfl

end LogRank.MixedAnd
