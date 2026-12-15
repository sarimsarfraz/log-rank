module

public import LogRank.Products.Rank

/-!
# Rank bounds for restrictions of group multiplication matrices

A basis of rows, plus at most one more row, covers the columns by
occurrences of a prescribed sign. A monochromatic rectangle bounds
the sum of the rank on all its rows and the rank on all its columns.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Matrix Finset
namespace LogRank
variable {G : Type} [Group G] [Fintype G]

/-- A set of at most r+1 translates of the minority support covers the group. -/
theorem minority_density (f : G → Bool) (b : Bool) (hne : ∃ x, f x ≠ b) :
    Fintype.card G ≤ ((productMatrix f).rank + 1) *
      (Finset.univ.filter fun x => f x ≠ b).card := by
  obtain ⟨a, c, ha⟩ := Products.row_expansion f
  obtain ⟨z, hz⟩ := hne
  have hfill : ∃ u : G, ∀ y : G, (∀ i, f (a i * y) = b) → f (u * y) ≠ b := by
    by_cases h : ∃ y, ∀ i, f (a i * y) = b
    · obtain ⟨y₀, h₀⟩ := h
      let u := z * y₀⁻¹
      refine ⟨u, fun y hy hbad => ?_⟩
      have he : sign (f (u * y₀)) = sign (f (u * y)) := by
        rw [ha u y₀, ha u y]
        simp only [h₀, hy]
      rw [show u * y₀ = z by simp [u], hbad] at he
      cases hf : f z <;> cases b <;> norm_num [hf, sign] at he <;> simp [hf] at hz
    · exact ⟨1, fun y hy => (h ⟨y, hy⟩).elim⟩
  obtain ⟨u, hu⟩ := hfill
  let S := insert u (Finset.univ.image a)
  let T := Finset.univ.filter fun x => f x ≠ b
  have hcover : Finset.univ ⊆ (S ×ˢ T).image (fun p => p.1⁻¹ * p.2) := by
    intro y _
    have h : ∃ x ∈ S, f (x * y) ≠ b := by
      by_contra! h
      exact hu y (fun i => h (a i) (by simp [S])) (h u (by simp [S]))
    obtain ⟨x, hx, hy⟩ := h
    exact mem_image.mpr ⟨(x, x * y), mem_product.mpr ⟨hx, by simp [T, hy]⟩,
      inv_mul_cancel_left _ _⟩
  have hs : S.card ≤ (productMatrix f).rank + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (by simp)) 1)
  rw [← Finset.card_univ]
  refine (card_le_card hcover).trans (card_image_le.trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul_right _ hs

/-- The row and column ranks overlap by at most the rank on the common block. -/
lemma product_rank_overlap {X Y : Type} [Fintype Y] (f : G → Bool)
    (u : X → G) (v : Y → G) :
    ((productMatrix f).submatrix u id).rank + ((productMatrix f).submatrix id v).rank ≤
      ((productMatrix f).submatrix u v).rank + (productMatrix f).rank := by
  obtain ⟨a, c, ha⟩ := Products.row_expansion f
  let A := Matrix.of c
  let B := Matrix.of (fun i y => sign (f (a i * y)))
  have he : productMatrix f = A * B := by
    ext x y
    rw [Matrix.mul_apply]
    exact ha x y
  have hs := rank_mul_ge (A.submatrix u id) (B.submatrix id v)
  rw [Fintype.card_fin] at hs
  have hrow := rank_mul_le_left (A.submatrix u id) (B.submatrix id id)
  have hcol := rank_mul_le_right (A.submatrix id id) (B.submatrix id v)
  have sub (X Y : Type) (s : X → G) (t : Y → G) :
      A.submatrix s id * B.submatrix id t = (productMatrix f).submatrix s t := by
    exact (submatrix_mul_equiv A B s (Equiv.refl _) t).trans
      (congrArg (fun M : Matrix G G ℝ => M.submatrix s t) he.symm)
  rw [sub] at hs hrow hcol
  exact (Nat.add_le_add hrow hcol).trans hs

lemma product_rank_restriction (f : G → Bool) (u v : G) (H : Subgroup G) :
    (productMatrix (fun x : H => f (u * x * v))).rank ≤ (productMatrix f).rank := by
  let s (x : H) := u * (x : G)
  let t (y : H) := (y : G) * v
  have he : productMatrix (fun x : H => f (u * x * v)) =
      (productMatrix f).submatrix s t := by
    ext x y
    simp only [productMatrix, of_apply, submatrix_apply, s, t, Subgroup.coe_mul, mul_assoc]
  rw [he]
  exact rank_submatrix_le _ _ _

lemma coset_rank_dichotomy (f : G → Bool) (g : G) (H : Subgroup G)
    (hc : ∀ x : H, f (g * x) = f g) :
    (∀ v : G, 2 * (productMatrix (fun x : H => f (g * x * v))).rank ≤
      (productMatrix f).rank + 1) ∨
    (∀ u : G, 2 * (productMatrix (fun x : H => f (u * x * 1))).rank ≤
      (productMatrix f).rank + 1) := by
  let s (x : H) := g * (x : G)
  let t (x : H) := (x : G)
  have hconst : (productMatrix f).submatrix s t =
      vecMulVec (fun _ : H => sign (f g)) (fun _ : H => 1) := by
    ext x y
    simpa only [s, t, productMatrix, submatrix_apply, of_apply, mul_assoc, vecMulVec_apply,
      mul_one, Subgroup.coe_mul] using congrArg sign (hc (x * y))
  have hsum := product_rank_overlap f s t
  rw [hconst] at hsum
  have hsum' := hsum.trans (Nat.add_le_add_right (rank_vecMulVec_le _ _) _)
  by_cases hr : 2 * ((productMatrix f).submatrix s id).rank ≤ (productMatrix f).rank + 1
  · left
    intro v
    have he : productMatrix (fun x : H => f (g * x * v)) =
        ((productMatrix f).submatrix s id).submatrix id (fun y : H => (y : G) * v) := by
      ext x y
      simp only [productMatrix, of_apply, submatrix_apply, id, s, Subgroup.coe_mul, mul_assoc]
    rw [he]
    exact (Nat.mul_le_mul_left _ (rank_submatrix_le _ _ _)).trans hr
  right
  intro u
  have he : productMatrix (fun x : H => f (u * x * 1)) =
      ((productMatrix f).submatrix id t).submatrix (fun x : H => u * (x : G)) id := by
    ext x y
    simp only [productMatrix, of_apply, submatrix_apply, id, t, Subgroup.coe_mul,
      mul_assoc, mul_one]
  rw [he]
  exact (Nat.mul_le_mul_left _ (rank_submatrix_le _ _ _)).trans (by omega)

end LogRank
