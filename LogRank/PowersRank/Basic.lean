module

public import LogRank.PowersRank.Spec

/-!
# Tensor rank is at least rank and decreases on submatrices
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRank
open Entropy PowersEntropy Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} [Fintype X] [Fintype Y]

variable {X' Y' : Type} [Fintype X'] [Fintype Y']

omit [Fintype X] [Fintype X'] in
theorem rowPower_submatrix_le (M : Matrix X Y ℝ) (m : ℕ) (x : X' → X) (y : Y' → Y) :
    (rowPower (M.submatrix x y) m).rank ≤ (rowPower M m).rank :=
  (rowPower M m).rank_submatrix_le x (fun a : Fin m → Y' => y ∘ a)

theorem degree_submatrix_le (M : Matrix X Y ℝ) (m : ℕ) (x : X' → X) (y : Y' → Y) :
    degree (M.submatrix x y) m ≤ degree M m :=
  min_le_min (rowPower_submatrix_le M m x y) (rowPower_submatrix_le Mᵀ m y x)

theorem degree_transpose (M : Matrix X Y ℝ) (m : ℕ) : degree Mᵀ m = degree M m := by
  rw [degree,degree,transpose_transpose,min_comm]

omit [Fintype X] [Fintype Y] in
lemma independent_rows (M : Matrix X Y ℝ) (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, U.card = rankOn M S T ∧
      LinearIndependent ℝ (fun x : U => fun y : T => M x y) := by
  obtain ⟨U,hu,hc,hs⟩ := basis_exists M S T
  refine ⟨U,hu,hc,?_⟩
  let N := M.submatrix (fun i : U => i.val) (fun j : T => j.val)
  change LinearIndependent ℝ N.row
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← N.rank_eq_finrank_span_row,
    Fintype.card_coe]
  exact le_antisymm (hc.trans_le hs.rank_le) (rankOn_le_card M U T)

omit [Fintype X] in
lemma power_dot (M N : Matrix X Y ℝ) (m : ℕ) (x z : X) :
    (rowPower M m * (rowPower N m)ᵀ) x z = (M*Nᵀ) x z ^ m := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [transpose_apply,rowPower,of_apply,← prod_mul_distrib]
  have he := Fintype.prod_sum (κ := fun _ : Fin m => Y) (fun _ y => M x y * N z y)
  rw [prod_const,card_univ,Fintype.card_fin] at he
  exact he.symm

lemma independent_power_rank (M : Matrix X Y ℝ) (h : LinearIndependent ℝ M.row)
    {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card X ≤ (rowPower M m).rank := by
  have hx (x : X) : ∃ v : Y → ℝ, M *ᵥ v = fun z => (1 : Matrix X X ℝ) z x :=
    h.mulVec_surjective _
  choose v hv using hx
  let N : Matrix X Y ℝ := of v
  have he : M * Nᵀ = 1 := by
    ext x y
    exact congrFun (hv y) x
  have hu : rowPower M m * (rowPower N m)ᵀ = 1 := by
    ext x z
    rw [power_dot,he,Matrix.one_apply]
    split
    · exact one_pow _
    exact zero_pow (by omega)
  rw [← Matrix.rank_one (R := ℝ),← hu]
  exact rank_mul_le_left _ _

theorem rank_le_rowPower (M : Matrix X Y ℝ) {m : ℕ} (hm : 1 ≤ m) :
    M.rank ≤ (rowPower M m).rank := by
  obtain ⟨U,_,hc,hi⟩ := independent_rows M univ univ
  rw [rankOn_univ] at hc
  rw [← hc,← Fintype.card_coe]
  let f : U → X := Subtype.val
  let g : ↥(univ : Finset Y) → Y := Subtype.val
  exact (independent_power_rank (M.submatrix f g) hi hm).trans
    (rowPower_submatrix_le M m f g)

theorem rank_le_degree (M : Matrix X Y ℝ) {m : ℕ} (hm : 1 ≤ m) : M.rank ≤ degree M m :=
  le_min (rank_le_rowPower M hm) (M.rank_transpose.symm.trans_le (rank_le_rowPower Mᵀ hm))

end LogRank.PowersRank
