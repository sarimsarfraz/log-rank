module
public import LogRank.Flat.Extension
public import LogRank.Flat.Tag

/-!
# Reduction of each message pair to a long box

Dimensions with both coordinates known are replaced by dummy variables.
The padded matrix is a submatrix with repetitions, so its real rank
is bounded by that of the original matrix. The common coordinate type
survives every branch, including the case of no active dimensions.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open scoped Classical

variable {ι : Type} {n m : ι → ℕ} {C r : ℕ}

def wide (r : ℕ) (n : ι → ℕ) : ι → ℕ := fun i => max (n i) (width r)

lemma wide_long (r : ℕ) (n m : ι → ℕ) : Long r (wide r n) (wide r m) :=
  fun _ => ⟨le_max_right _ _,le_max_right _ _⟩

def messages (C : ℕ) (hr : 0 < r) (x : Box n) (i : ι) := tag C hr (x i)

def padded (C r : ℕ) (f : (ι → ℤ) → Bool) (x₀ : Box n) (y₀ : Box m) (z : ι → ℤ) : Bool :=
  f (fun i => if active C r (x₀ i) (y₀ i) then z i else point x₀ i + point y₀ i)

lemma Admissible.flip (h : Admissible C r n m) : Admissible C r m n := by
  intro i
  exact (h i).imp And.symm And.symm

def project (hr : 0 < r) (h : Admissible C r n m) (x₀ : Box n) (y₀ : Box m)
    (x : Box (wide r n)) : Box n := fun i =>
  if ha : active C r (x₀ i) (y₀ i) then
    ⟨(x i).val,by
      have hi := (ha.long hr (h i)).1
      simpa only [wide,max_eq_left hi] using (x i).isLt⟩
  else x₀ i

lemma rank_padded [Fintype ι] (hr : 0 < r) (h : Admissible C r n m)
    (f : (ι → ℤ) → Bool) (x₀ : Box n) (y₀ : Box m) :
    (matrix (wide r n) (wide r m) (padded C r f x₀ y₀)).rank ≤ (matrix n m f).rank := by
  have he : matrix (wide r n) (wide r m) (padded C r f x₀ y₀) =
      (matrix n m f).submatrix (project hr h x₀ y₀) (project hr h.flip y₀ x₀) := by
    ext x y
    apply congrArg sign
    apply congrArg f
    funext i
    by_cases ha : active C r (x₀ i) (y₀ i)
    · simp only [ha,ha.flip,ite_true,point,Pi.add_apply,project,dite_true]
    have hb : ¬active C r (y₀ i) (x₀ i) := fun hb => ha hb.flip
    simp only [ha,hb,ite_false,point,Pi.add_apply,project,dite_false]
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

def position (C r : ℕ) (x₀ : Box n) (y₀ : Box m) (x : Box n) (i : ι) : ℤ :=
  if active C r (x₀ i) (y₀ i) then
    (x i).val + (correction (margin r) (x₀ i) - correction (margin r) (y₀ i))
  else margin r

lemma position_inside {hr : 0 < r} (h : Admissible C r n m)
    {x₀ : Box n} {y₀ : Box m} {x : Box n} (hx : messages C hr x = messages C hr x₀) :
    ∃ u : Frame (wide r n) (margin r), u.p = position C r x₀ y₀ x := by
  apply Frame.exists_p
  intro i
  unfold position
  split
  next ha =>
    have hi := (ha.long hr (h i)).1
    rw [wide,max_eq_left hi]
    exact adjust (congrFun hx i) ha hi
  have h₁ : width r ≤ wide r n i := le_max_right _ _
  have h₂ := four_margin r
  have hp : 0 < margin r := by unfold margin; positivity
  omega

lemma padded_position {hr : 0 < r} (f : (ι → ℤ) → Bool) {x₀ x : Box n} {y₀ y : Box m}
    (hx : messages C hr x = messages C hr x₀) (hy : messages C hr y = messages C hr y₀) :
    padded C r f x₀ y₀ (position C r x₀ y₀ x + position C r y₀ x₀ y) =
      f (point x + point y) := by
  apply congrArg f
  funext i
  by_cases ha : active C r (x₀ i) (y₀ i)
  · simp only [ha,ha.flip,ite_true,position,point,Pi.add_apply]
    abel
  have he := known_eq (congrFun hx i) (fun h => ha (Or.inl h))
  have hf := known_eq (congrFun hy i) (fun h => ha (Or.inr h))
  simp only [ha,ite_false,point,Pi.add_apply,he,hf]

end LogRank.Flat
