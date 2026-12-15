module

public import LogRank.Lift.Matrix

/-!
# Orthogonal projections over the reals

Construct a projection onto a row space from an arbitrary basis and its Gram
matrix. A separate block estimate below turns approximate diagonalization by
a partition into an upper bound on the number of nonempty blocks.
-/

@[expose] public section
noncomputable section

open Matrix Finset

namespace LogRank.Lift

variable {ι α β : Type*} [Fintype ι] [Fintype α]

structure PositiveContraction (P : Matrix ι ι ℝ) : Prop where
  symm : Pᵀ = P
  pos : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v)
  op : OpLE P 1

theorem PositiveContraction.average [Nonempty α] {A : α → Matrix ι ι ℝ}
    (h : ∀ x, PositiveContraction (A x)) : PositiveContraction (mavg A) where
  symm := mavg_transpose fun x ↦ (h x).symm
  pos v := by
    rw [mavg_dot]
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ (h x).pos v)
  op := OpLE.average fun x ↦ (h x).op

theorem PositiveContraction.of_projection {P : Matrix ι ι ℝ}
    (hs : Pᵀ = P) (hid : P * P = P) : PositiveContraction P := by
  have h (v : ι → ℝ) : v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    calc
      _ = v ⬝ᵥ ((P * P) *ᵥ v) := by rw [hid]
      _ = _ := by rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hs]
  refine ⟨hs, fun v ↦ (len_nonneg _).trans_eq (h v).symm, fun v ↦ ?_⟩
  linarith [two_dot_le v (P *ᵥ v), h v]

theorem PositiveContraction.entry {A : Matrix ι ι ℝ} (h : PositiveContraction A)
    (i j : ι) : 2 * A i j ≤ A i i + A j j := by
  classical
  have hp := h.pos (Pi.single i 1 - Pi.single j 1)
  simp only [mulVec_sub, sub_dotProduct, single_dotProduct, mulVec_single_one, Pi.sub_apply,
    Matrix.col_apply, one_mul, show A j i = A i j from congrFun (congrFun h.symm i) j] at hp
  linarith

theorem projection_exists (W : Matrix α ι ℝ) :
    ∃ P : Matrix ι ι ℝ, PositiveContraction P ∧ P.trace = W.rank ∧
      ∀ x : α, P *ᵥ W.row x = W.row x := by
  classical
  let V := Submodule.span ℝ (Set.range W.row)
  let b := Module.finBasis ℝ V
  let L : Matrix ι (Fin (Module.finrank ℝ V)) ℝ := Matrix.of (fun i j ↦ (b j).val i)
  have hL : LinearIndependent ℝ L.col :=
    b.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  have hV : LinearMap.range L.mulVecLin = V := by
    rw [range_mulVecLin]
    change Submodule.span ℝ (Set.range (V.subtype ∘ b)) = V
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hinj : Function.Injective L.mulVecLin := mulVec_injective_iff.mpr hL
  have hLL : IsUnit (Lᵀ * L).det := by
    rw [← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit, ← mulVec_injective_iff]
    change Function.Injective (Lᵀ * L).mulVecLin
    rw [← LinearMap.ker_eq_bot, ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact hinj
  let P := L * (Lᵀ * L)⁻¹ * Lᵀ
  have hPL : P * L = L := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hLL,
      Matrix.mul_one]
  have hPs : Pᵀ = P := by
    simp only [P, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
  have hPi : P * P = P := by
    calc
      _ = P * (L * (Lᵀ * L)⁻¹ * Lᵀ) := rfl
      _ = P := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPL]
  refine ⟨P, .of_projection hPs hPi, ?_, fun x ↦ ?_⟩
  · unfold P
    rw [trace_mul_cycle, mul_nonsing_inv _ hLL, trace_one, Fintype.card_fin,
      W.rank_eq_finrank_span_row]
  · have hx : W.row x ∈ LinearMap.range L.mulVecLin :=
      hV.symm ▸ (show W.row x ∈ V from Submodule.subset_span (Set.mem_range_self x))
    obtain ⟨v, hv⟩ := hx
    rw [← hv, mulVecLin_apply, mulVec_mulVec, hPL]

/-- Two upper bounds on a block sum: its size by contraction, and its size
times its trace by positivity. Their minimum is at most size minus one plus trace. -/
theorem PositiveContraction.block {A : Matrix ι ι ℝ} (hA : PositiveContraction A)
    {C : Finset ι} (hC : C.Nonempty) :
    (∑ i ∈ C, ∑ j ∈ C, A i j) ≤ (C.card : ℝ) - 1 + ∑ i ∈ C, A i i := by
  classical
  let v : ι → ℝ := fun i ↦ if i ∈ C then 1 else 0
  have hsize : (∑ i ∈ C, ∑ j ∈ C, A i j) ≤ (C.card : ℝ) := by
    have h := (le_abs_self _).trans (hA.op.quadratic zero_le_one v)
    simpa [dotProduct, mulVec, v, ite_mul, mul_ite, ← sum_filter] using h
  have hsum := sum_le_sum (s := C) fun i _ ↦ sum_le_sum (s := C) fun j _ ↦ hA.entry i j
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have hc : (1 : ℝ) ≤ C.card := Nat.one_le_cast.mpr (card_pos.mpr hC)
  by_cases ht : (1 : ℝ) ≤ ∑ i ∈ C, A i i
  · linarith
  · linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (le_of_not_ge ht))]

/-- Estimate the sum of all entries by grouping into fibers and discarding
off-block terms at a cost of `r²δ`. -/
theorem PositiveContraction.partition {A : Matrix ι ι ℝ} (hA : PositiveContraction A)
    [DecidableEq β] (q : ι → β) {δ : ℝ} (hδ : 0 ≤ δ)
    (hoff : ∀ i j, q i ≠ q j → A i j ≤ δ) :
    ∑ i, ∑ j, A i j ≤
      (Fintype.card ι : ℝ) - (univ.image q).card + A.trace + (Fintype.card ι : ℝ)^2 * δ := by
  let U := univ.image q
  let C := fun b ↦ univ.filter (fun i ↦ q i = b)
  have hU (i) (hi : i ∈ univ) : q i ∈ U := mem_image_of_mem q hi
  have hCn (b) (hb : b ∈ U) : (C b).Nonempty := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    exact ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
  have hsize : (∑ b ∈ U, ((C b).card : ℝ)) = Fintype.card ι := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := U) (f := q) hU
    rw [card_univ] at h
    exact_mod_cast h.symm
  have hdiag : (∑ b ∈ U, ∑ i ∈ C b, A i i) = A.trace :=
    sum_fiberwise_of_maps_to hU (fun i ↦ A i i)
  calc
    _ ≤ ∑ i, ((∑ j ∈ C (q i), A i j) + (Fintype.card ι : ℝ) * δ) := by
      apply sum_le_sum
      intro i _
      unfold C
      rw [sum_filter, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      by_cases he : q j = q i
      · simp [he, hδ]
      · simpa [he] using hoff i j (Ne.symm he)
    _ = (∑ b ∈ U, ∑ i ∈ C b, ∑ j ∈ C b, A i j) + (Fintype.card ι : ℝ)^2 * δ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sq, mul_assoc]
      congr 1
      rw [← sum_fiberwise_of_maps_to hU (fun i ↦ ∑ j ∈ C (q i), A i j)]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ ≤ (∑ b ∈ U, ((C b).card - 1 + ∑ i ∈ C b, A i i)) + (Fintype.card ι : ℝ)^2 * δ :=
      add_le_add (sum_le_sum fun b hb ↦ hA.block (hCn b hb)) le_rfl
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hsize, hdiag, sum_const,
      nsmul_eq_mul, mul_one]

end LogRank.Lift
