module

public import LogRank.Interaction.Clifford.System

/-!
# Equivariant coarsening

An equivariant map of labels combines each fiber into a single piece.
The new labels are exactly the image of the active labels, and partial
characters add over each fiber.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford.System
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G X B ι : Type} [Group G] [Fintype X] [Fintype B]
  [Fintype ι] [DecidableEq ι]
  {U : URep G ι} {α : G →* Equiv.Perm X} (S : System U α)
  (r : X → B) (β : G →* Equiv.Perm B) (hr : ∀ g x, r (α g x) = β g (r x))

def piece (b : B) : Matrix ι ι ℂ := ∑ x, if r x = b then S.p x else 0

omit [Fintype B] in
theorem piece_p (b : B) (x : X) :
    S.piece r b * S.p x = if r x = b then S.p x else 0 := by
  rw [piece,Matrix.sum_mul,sum_eq_single_of_mem x (mem_univ _)]
  · rw [ite_mul,S.idem,Matrix.zero_mul]
  intro y _ hy
  rw [ite_mul,S.orthogonal hy,Matrix.zero_mul,ite_self]

omit [Fintype B] in
theorem piece_mul (a b : B) :
    S.piece r a * S.piece r b = if a = b then S.piece r b else 0 := by
  have he (x : X) :
      S.piece r a * (if r x = b then S.p x else 0) =
      if a = b then (if r x = b then S.p x else 0) else 0 := by
    by_cases hb : r x = b
    · rw [ite_eq_left hb,piece_p,hb,eq_comm (a := b)]
    rw [ite_eq_right hb,Matrix.mul_zero,ite_self]
  unfold piece at *
  rw [Matrix.mul_sum]
  by_cases h : a = b
  · rw [ite_eq_left h]
    exact sum_congr rfl fun x _ => (he x).trans (ite_eq_left h)
  rw [ite_eq_right h]
  exact sum_eq_zero fun x _ => (he x).trans (ite_eq_right h)

def coarse : System U β where
  p := S.piece r
  adjoint b := by
    rw [piece,Matrix.conjTranspose_sum]
    refine sum_congr rfl fun x _ => ?_
    split
    · exact S.adjoint _
    exact Matrix.conjTranspose_zero
  idem b := (S.piece_mul r b b).trans (ite_eq_left rfl)
  orthogonal := fun h => (S.piece_mul r _ _).trans (ite_eq_right h)
  total := by
    simp only [piece]
    rw [sum_comm]
    simpa only [sum_ite_eq,mem_univ,ite_true] using S.total
  move g b := by
    rw [piece,piece,Matrix.mul_sum,Matrix.sum_mul]
    refine Fintype.sum_equiv (α g) _ _ fun x => ?_
    rw [hr,(β g).injective.eq_iff,mul_ite,ite_mul,Matrix.mul_zero,Matrix.zero_mul,S.move]

include hr

theorem coarse_labels : (S.coarse r β hr).labels = S.labels.image r := by
  ext b
  rw [mem_labels,mem_image]
  change S.piece r b ≠ 0 ↔ _
  constructor
  · intro h
    by_contra! hnone
    apply h
    rw [piece]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ S.labels
    · exact ite_eq_right (hnone x hx)
    rw [mem_labels,not_not] at hx
    rw [hx,ite_self]
  rintro ⟨x,hx,rfl⟩ hz
  have he := S.piece_p r (r x) x
  rw [hz,Matrix.zero_mul,ite_eq_left rfl] at he
  exact (S.mem_labels x).mp hx he.symm

theorem coarse_partialChar (b : B) (g : G) :
    (S.coarse r β hr).partialChar b g = ∑ x, if r x = b then S.partialChar x g else 0 := by
  change (U.mat g * S.piece r b).trace = _
  rw [piece,Matrix.mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun x _ => ?_
  split
  · rfl
  rw [Matrix.mul_zero,Matrix.trace_zero]

end LogRank.Interaction.Clifford.System
