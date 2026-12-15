module
public import Challenge

/-!
# Local translation gives a linear operator

Rows are vectors in their actual span, and columns are evaluation
functionals on that span. A full-rank submatrix simultaneously supplies
a spanning family of rows and a separating family of columns. A shifted
row family of full rank makes the shift invertible.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Module Submodule
open scoped Classical

variable {X Y U V : Type} (A : Matrix X Y ℝ)

def rows : Submodule ℝ (Y → ℝ) := span ℝ (Set.range A.row)

def row (x : X) : rows A := ⟨A.row x,subset_span (Set.mem_range_self x)⟩

def col (y : Y) : rows A →ₗ[ℝ] ℝ :=
  (LinearMap.proj y).comp (rows A).subtype

lemma row_col (x : X) (y : Y) : col A y (row A x) = A x y := rfl

def test (β : V → Y) : rows A →ₗ[ℝ] (V → ℝ) :=
  (LinearMap.funLeft ℝ ℝ β).comp (rows A).subtype

structure Full (α : U → X) (β : V → Y) : Prop where
  spanning : span ℝ (Set.range (row A ∘ α)) = ⊤
  separating : (test A β).ker = ⊥

lemma finrank_rows [Fintype Y] [Finite X] : finrank ℝ (rows A) = A.rank :=
  A.rank_eq_finrank_span_row.symm

variable {A} {α α' : U → X} {β β' : V → Y}

theorem full_of_rank [Fintype Y] [Finite X] [Fintype V] [Finite U]
    (h : A.rank ≤ (A.submatrix α β).rank) : Full A α β := by
  let W := span ℝ (Set.range (row A ∘ α))
  let T := test A β
  have hmap : map T W = rows (A.submatrix α β) := by
    unfold W
    rw [map_span,← Set.range_comp]
    rfl
  have he : finrank ℝ (rows A) ≤ finrank ℝ (map T W) := by
    rw [hmap,finrank_rows,finrank_rows]
    exact h
  have hw : W = ⊤ := eq_top_of_finrank_eq
    (le_antisymm W.finrank_le (he.trans (Submodule.finrank_map_le _ _)))
  constructor
  · exact hw
  rw [hw,Submodule.map_top] at he
  change T.ker = ⊥
  apply Submodule.finrank_eq_zero.mp
  have := T.finrank_range_add_finrank_ker
  omega

lemma Full.ext (h : Full A α β) {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    {f g : rows A →ₗ[ℝ] Z} (he : ∀ x, f (row A (α x)) = g (row A (α x))) : f = g :=
  LinearMap.ext_on h.spanning (by rintro _ ⟨x,rfl⟩; exact he x)

theorem Full.shift [Fintype Y] (h : Full A α β) (h' : Full A α' β)
    (he : ∀ x y, A (α' x) (β y) = A (α x) (β' y)) :
    ∃ T : rows A ≃ₗ[ℝ] rows A, (∀ x, T (row A (α x)) = row A (α' x)) ∧
      ∀ v y, col A (β y) (T v) = col A (β' y) v := by
  let T := (test A β).leftInverse.comp (test A β')
  have ht (x) : T (row A (α x)) = row A (α' x) := by
    have hv : test A β' (row A (α x)) = test A β (row A (α' x)) :=
      funext fun y => (he x y).symm
    unfold T
    rw [LinearMap.comp_apply,hv,LinearMap.leftInverse_apply_of_inj h.separating]
  have htop : T.range = ⊤ := by
    apply top_unique
    rw [← h'.spanning]
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,ht x⟩
  have hs := LinearMap.range_eq_top.mp htop
  refine ⟨LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩,ht,?_⟩
  intro v y
  have hx : (col A (β y)).comp T = col A (β' y) := by
    apply h.ext
    intro x
    rw [LinearMap.comp_apply,ht,row_col,row_col,he]
  exact DFunLike.congr_fun hx v

end LogRank.Flat
