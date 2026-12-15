module

public import LogRank.Lift.Shift
public import LogRank.Fourier

/-!
# A protocol yields a dense Walsh restriction of small rank

Follow a larger half at each communication node. The resulting rectangle
has both sides of density at least `2⁻ᴰ`. Fourier factorization over the
reals and the rank inequality for a product give the rank bound.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Classical

namespace LogRank.Lift

theorem large_fiber {X : Type} (q : X → Bool) (S : Finset X) :
    ∃ b, S.card ≤ (S.filter (fun x ↦ q x = b)).card * 2 := by
  have h := card_filter_add_card_filter_not (s := S) (fun x ↦ q x = true)
  simp only [Bool.not_eq_true] at h
  by_cases ht : S.card ≤ (S.filter (fun x ↦ q x = true)).card * 2
  · exact ⟨true, ht⟩
  · exact ⟨false, by omega⟩

theorem protocol_rectangle {X Y : Type} {F : X → Y → Bool} {d : ℕ} (h : Protocol F d)
    (A : Finset X) (B : Finset Y) :
    ∃ A' : Finset X, ∃ B' : Finset Y, ∃ b : Bool, A' ⊆ A ∧ B' ⊆ B ∧
      A.card ≤ A'.card * 2^d ∧ B.card ≤ B'.card * 2^d ∧
      ∀ x ∈ A', ∀ y ∈ B', F x y = b := by
  induction h generalizing A B with
  | leaf b n =>
    exact ⟨A, B, b, Subset.rfl, Subset.rfl, Nat.le_mul_of_pos_right _ (by positivity),
      Nat.le_mul_of_pos_right _ (by positivity), fun _ _ _ _ ↦ rfl⟩
  | alice q F n _ ih =>
    obtain ⟨c, hc⟩ := large_fiber q A
    obtain ⟨A', B', b, ha, hb, hA, hB, he⟩ := ih c (A.filter (fun x ↦ q x = c)) B
    refine ⟨A', B', b, ha.trans (filter_subset _ _), hb, ?_, ?_, fun x hx y hy ↦ ?_⟩
    · rw [pow_succ, ← mul_assoc]
      omega
    · rw [pow_succ, ← mul_assoc]
      omega
    · change F (q x) x y = b
      rw [(mem_filter.mp (ha hx)).2]
      exact he x hx y hy
  | bob q F n _ ih =>
    obtain ⟨c, hc⟩ := large_fiber q B
    obtain ⟨A', B', b, ha, hb, hA, hB, he⟩ := ih c A (B.filter (fun y ↦ q y = c))
    refine ⟨A', B', b, ha, hb.trans (filter_subset _ _), ?_, ?_, fun x hx y hy ↦ ?_⟩
    · rw [pow_succ, ← mul_assoc]
      omega
    · rw [pow_succ, ← mul_assoc]
      omega
    · change F (q y) x y = b
      rw [(mem_filter.mp (hb hy)).2]
      exact he x hx y hy

variable {G : Type} [AddCommGroup G] [Fintype G]

def realCoeff (f : G → Bool) (s : AddChar G ℂ) : ℝ :=
  (∑ x, sign (f x) * wal s x) / Fintype.card G

theorem realCoeff_eq (hG : ∀ x : G, x+x=0) (f : G → Bool) (s : AddChar G ℂ) :
    (realCoeff f s : ℂ) = coeff f s := by
  simp only [realCoeff, coeff, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← ofReal_wal hG, Complex.conj_ofReal]

theorem rectangle_rank (hG : ∀ x : G, x+x=0) (f : G → Bool)
    (X Y : Finset G) (b : Bool) (he : ∀ x ∈ X, ∀ y ∈ Y, f (x+y) = b) :
    (walsh (Subtype.val : support f → AddChar G ℂ) X).rank +
      (walsh (Subtype.val : support f → AddChar G ℂ) Y).rank ≤ 1 + sparsity f := by
  let a := (Subtype.val : support f → AddChar G ℂ)
  let C := fun s : support f ↦ realCoeff f s
  have hC (s : support f) : C s ≠ 0 := by
    intro h
    have hz : coeff f s = 0 := by rw [← realCoeff_eq hG]; exact_mod_cast h
    exact mem_support.mp s.property hz
  have hd : (diagonal C).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr (fun s _ ↦ hC s)
  let L := walsh a X
  let R := walsh a Y
  have hf : L * diagonal C * Rᵀ =
      vecMulVec (fun _ : X ↦ sign b) (fun _ : Y ↦ (1 : ℝ)) := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, vecMulVec_apply, mul_one]
    apply Complex.ofReal_injective
    rw [← he x x.property y y.property, fourier_inversion, ← sum_coe_sort (support f)]
    push_cast
    apply sum_congr rfl
    intro s _
    change (wal s (x : G) : ℂ) * (realCoeff f s : ℂ) * (wal s (y : G) : ℂ) =
      coeff f s * (s : AddChar G ℂ) ((x : G)+(y : G))
    rw [ofReal_wal hG, ofReal_wal hG, realCoeff_eq hG, AddChar.map_add_eq_mul]
    ring
  have h := rank_mul_ge (L * diagonal C) Rᵀ
  rw [rank_mul_eq_left_of_det_ne_zero _ _ hd, rank_transpose, hf, Fintype.card_coe] at h
  exact h.trans (Nat.add_le_add_right (rank_vecMulVec_le _ _) _)

theorem small_side (hG : ∀ x : G, x+x=0) (f : G → Bool) {D : ℕ}
    (h : Protocol (fun x y ↦ f (x+y)) D) :
    ∃ X : Finset G, Fintype.card G ≤ X.card * 2^D ∧
      2 * (walsh (Subtype.val : support f → AddChar G ℂ) X).rank ≤ 1 + sparsity f := by
  obtain ⟨X, Y, b, _, _, hX, hY, he⟩ := protocol_rectangle h univ univ
  rw [card_univ] at hX hY
  have hr := rectangle_rank hG f X Y b he
  by_cases hx : 2 * (walsh (Subtype.val : support f → AddChar G ℂ) X).rank ≤ 1 + sparsity f
  · exact ⟨X, hX, hx⟩
  · exact ⟨Y, hY, by omega⟩

end LogRank.Lift
