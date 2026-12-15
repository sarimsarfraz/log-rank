module
public import LogRank.Flat.Protocol

/-!
# Equal boxes, Hankel matrices and Toeplitz matrices

No nonemptiness hypotheses are needed. A zero-rank sign matrix has an
empty side and its communication cost is zero.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open scoped Classical

variable {ι : Type} [Fintype ι] {n m : ι → ℕ} {f : (ι → ℤ) → Bool}

lemma empty_rank (h : (matrix n m f).rank = 0) (C : ℕ) :
    ∃ k : ℕ, Protocol (fun x : Box n => fun y : Box m => f (point x + point y)) k ∧
      (k:ℝ) ≤ cost C (Fintype.card ι) (matrix n m f).rank := by
  have he : (fun x : Box n => fun y : Box m => f (point x + point y)) = fun _ _ => false := by
    funext x y
    have h0 := Submodule.finrank_eq_zero.mp ((finrank_rows (matrix n m f)).trans h)
    have hv : (matrix n m f).row x ∈ rows (matrix n m f) := (row (matrix n m f) x).property
    rw [h0,Submodule.mem_bot] at hv
    have hz : sign (f (point x + point y)) = 0 := congrFun hv y
    have hs := sign_sq (f (point x + point y))
    rw [hz] at hs
    norm_num at hs
  refine ⟨0,he.symm ▸ Protocol.leaf false _,?_⟩
  simp only [h,cost,Nat.cast_zero,mul_zero,Real.log_zero,zero_add]
  exact mul_nonneg (by norm_num) (stretchedCost_pos _).le

theorem boxes_of_abelian (ha : AbelianStretched) : BoxStretched := by
  intro C ι _ n m f h
  rcases Nat.eq_zero_or_pos (matrix n m f).rank with hr|hr
  · exact empty_rank hr C
  exact protocol_upper ha hr h f le_rfl

theorem squares_of_abelian (ha : AbelianStretched) : SquareBoxStretched := by
  intro ι _ n f
  rcases Nat.eq_zero_or_pos (matrix n n f).rank with hr|hr
  · exact empty_rank hr 9
  apply boxes_of_abelian ha
  intro i
  have hupper : width (matrix n n f).rank ≤ (2*(matrix n n f).rank)^9 := width_le 0 hr
  rcases le_total (width (matrix n n f).rank) (n i) with h|h
  · exact Or.inl ⟨h,h⟩
  exact Or.inr ⟨h.trans hupper,h.trans hupper⟩

theorem hankel_of_squares (ha : SquareBoxStretched) : HankelStretched := by
  intro n f
  let : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  let N (_ : Unit) := n
  let F (z : Unit → ℤ) := f (z ()).toNat
  let A := Matrix.of fun x y : Fin n => sign (f (x.val+y.val))
  let e := (Equiv.funUnique Unit (Fin n)).symm
  have he : matrix N N F = Matrix.reindex e e A := by
    ext x y
    change sign (f (((x ()).val:ℤ) + (y ()).val).toNat) = sign (f ((x ()).val+(y ()).val))
    congr 2
  obtain ⟨k,hp,hc⟩ := ha Unit N F
  rw [he,Matrix.rank_reindex,Fintype.card_unit] at hc
  refine ⟨k,?_,hc⟩
  have hh (x y : Fin n) : F (point (n := N) (e x) + point (n := N) (e y)) =
      f (x.val+y.val) := by
    change f ((x.val:ℤ)+y.val).toNat = _
    congr 1
  simpa only [hh] using hp.precomp e e

theorem toeplitz_of_hankel (ha : HankelStretched) : ToeplitzStretched := by
  intro n f
  let F (z : ℕ) := f ((z:ℤ) - (n:ℤ) + 1)
  let A := Matrix.of fun x y : Fin n => sign (f ((x.val:ℤ)-y.val))
  have h (x y : Fin n) : F (x.val+y.rev.val) = f ((x.val:ℤ)-y.val) := by
    unfold F
    apply congrArg f
    rw [Fin.val_rev]
    omega
  have he : (Matrix.of fun x y : Fin n => sign (F (x.val+y.val))) =
      Matrix.reindex (Equiv.refl _) Fin.revPerm A := by
    ext x y
    change sign (F (x.val+y.val)) = sign (f ((x.val:ℤ)-y.rev.val))
    simpa only [Fin.rev_rev] using congrArg sign (h x y.rev)
  obtain ⟨k,hp,hc⟩ := ha n F
  rw [he,Matrix.rank_reindex] at hc
  exact ⟨k,by simpa only [h,id] using hp.precomp id Fin.rev,hc⟩

end LogRank.Flat
