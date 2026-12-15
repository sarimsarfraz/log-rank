module
public import LogRank.Ordered.Probe

/-!
# A finite determinant witness with arbitrarily many available rows

A basis of the rows is finite because there are only k columns.
Thus the coordinate type itself need not be finite.
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Matrix Submodule
open scoped Classical

theorem exists_minor {k : ℕ} {ι : Type} (A : Fin k → ι → ℝ) :
    LinearIndependent ℝ A ↔
      ∃ σ : Fin k → ι, (Matrix.of fun i j => A j (σ i)).det ≠ 0 := by
  let M := Matrix.of fun (i : ι) (j : Fin k) => A j i
  constructor
  · intro h
    obtain ⟨J,a,_,hs,hi⟩ := exists_linearIndependent' ℝ M.row
    let : Finite J := hi.finite
    let : Fintype J := Fintype.ofFinite J
    let N := M.submatrix a id
    have ha (i : ι) : M.row i ∈ span ℝ (Set.range (M.row ∘ a)) := by
      rw [hs]
      exact subset_span (Set.mem_range_self i)
    choose c hc using fun i => (mem_span_range_iff_exists_fun ℝ).mp (ha i)
    have he : M = Matrix.of c * N := by
      ext i j
      rw [Matrix.mul_apply]
      simpa only [N, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        row_apply, submatrix_apply, id_eq, of_apply] using (congrFun (hc i) j).symm
    have hm : M.rank = k := by
      rw [M.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp h).symm.trans (Fintype.card_fin k)
    have hj : Fintype.card J = k := by
      have hn : N.rank = Fintype.card J := LinearIndependent.rank_matrix (M := N) hi
      refine hn.symm.trans ((le_antisymm (M.rank_submatrix_le a id) ?_).trans hm)
      exact (congrArg Matrix.rank he).le.trans (rank_mul_le_right (Matrix.of c) N)
    let e := (Fintype.equivFinOfCardEq hj).symm
    refine ⟨a ∘ e,?_⟩
    rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
    exact hi.comp e e.injective
  · rintro ⟨σ,hσ⟩
    let L : (ι → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      ⟨⟨fun v => v ∘ σ,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    exact LinearIndependent.of_comp L (Matrix.linearIndependent_cols_of_det_ne_zero hσ)

end LogRank.Ordered
