module
public import LogRank.Flat.Action
public import LogRank.Flat.Shift

/-!
# The shift representation on a flat part of the rank sequence

Two nested layers suffice. The twice-trimmed row family is contained
in each shifted once-trimmed row family. Its full rank proves both
surjectivity of every shift and commutation on the whole row space.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Module LogRank.Flat.Frame
open scoped Classical

variable {ι : Type} [Fintype ι] {n m : ι → ℕ} {f : (ι → ℤ) → Bool} {t r : ℕ}

omit [Fintype ι] in
def trimmed (n m : ι → ℕ) (f : (ι → ℤ) → Bool) (t : ℕ) : Matrix (Frame n t) (Frame m t) ℝ :=
  (matrix n m f).submatrix Subtype.val Subtype.val

lemma trimmed_le (n m : ι → ℕ) (f : (ι → ℤ) → Bool) (t : ℕ) :
    (trimmed n m f t).rank ≤ (matrix n m f).rank :=
  Matrix.rank_submatrix_le _ _ _

def Stable (n m : ι → ℕ) (f : (ι → ℤ) → Bool) (t : ℕ) : Prop :=
  (trimmed n m f t).rank ≤ (trimmed n m f (t+2)).rank

lemma exists_stable (hr : (matrix n m f).rank ≤ r) :
    ∃ t ≤ 2*r, Stable n m f t := by
  let u (k : ℕ) := r - (trimmed n m f (2*k)).rank
  obtain ⟨k,hk,hs⟩ := plateau (u := u) (r := r) fun _ => Nat.sub_le _ _
  refine ⟨2*k,by omega,?_⟩
  have h₁ := (trimmed_le n m f (2*k)).trans hr
  have h₂ := (trimmed_le n m f (2*k+2)).trans hr
  unfold u at hs
  rw [Nat.mul_succ] at hs
  unfold Stable
  omega

namespace Stable

lemma twice (h : Stable n m f t) :
    Full (trimmed n m f t) (here ∘ here) (here ∘ here) :=
  full_of_rank h

lemma once (h : Stable n m f t) :
    Full (trimmed n m f t) here here :=
  full_of_rank (h.trans (((trimmed n m f t).submatrix here here).rank_submatrix_le
    (here (n := n) (t := t+1)) (here (n := m) (t := t+1))))

lemma shifted (h : Stable n m f t) (i : ι) :
    Full (trimmed n m f t) (up i) here := by
  let A := trimmed n m f t
  have he : (A.submatrix (up i) here).submatrix (down i) here = trimmed n m f (t+2) := by
    ext x y
    rw [Matrix.submatrix_apply,Matrix.submatrix_apply,up_down]
    rfl
  exact full_of_rank (h.trans (he ▸ (A.submatrix (up i) here).rank_submatrix_le (down i) here))

lemma shift (h : Stable n m f t) (i : ι) :
    let A := trimmed n m f t
    ∃ D : rows A ≃ₗ[ℝ] rows A,
      (∀ x : Frame n (t+1), D (row A x.here) = row A (up i x)) ∧
      ∀ v (y : Frame m (t+1)), col A y.here (D v) = col A (up i y) v := by
  apply h.once.shift (β' := up i) (h.shifted i)
  intro x y
  change sign (f ((up i x).p + y.here.p)) = sign (f (x.here.p + (up i y).p))
  rw [up_p,up_p,here_p,here_p,add_right_comm,add_assoc]

theorem representation (h : Stable n m f t) :
    let A := trimmed n m f t
    ∃ T : Action ι (rows A),
      (∀ i (x : Frame n (t+1)), act T (unit i) (row A x.here) = row A (up i x)) ∧
      ∀ i v (y : Frame m (t+1)), col A y.here (act T (unit i) v) = col A (up i y) v := by
  let A := trimmed n m f t
  choose D hD hc using h.shift
  have step (i j : ι) (x : Frame n (t+2)) :
      D i (D j (row A x.here.here)) = row A (up i (up j x)) := by
    rw [hD,← here_up,hD]
  have comm (i j : ι) : Commute (D i) (D j) := by
    apply LinearEquiv.toLinearMap_injective
    apply h.twice.ext
    intro x
    change D i (D j (row A x.here.here)) = D j (D i (row A x.here.here))
    rw [step,step,up_up]
  obtain ⟨T,hT⟩ := commuting_action D comm
  refine ⟨T,fun i x => ?_,fun i v y => ?_⟩
  · rw [hT,hD]
  · rw [hT,hc]

end Stable
end LogRank.Flat
