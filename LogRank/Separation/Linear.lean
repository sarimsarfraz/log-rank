module
public import LogRank.Separation.Image
public import LogRank.SimpleDegree.Size

/-! Separating families of size comparable in logarithm to the square root of log order. -/
@[expose] public section
noncomputable section
namespace LogRank.Separation
open Real Finset Subgroup
open scoped Classical Matrix

variable {G S I : Type} [Group G] [Group S]

open SimpleDegree Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable [Finite S] {n F : Type} [Fintype n] [DecidableEq n] [Field F] [Finite F]

lemma size {m q d : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (ht : q - 1 ≤ 2*d) (hc : q^(m-2) ≤ d) (hs : Nat.card S ≤ q^(200*m)^2) :
    log (Nat.card S:ℝ) ≤ 10^6 * log (2*(d:ℝ))^2 := by
  refine (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hs)).trans ?_
  rw [Nat.cast_pow,log_pow]
  push_cast
  calc
    _ = (200:ℝ)^2 * ((m:ℝ)^2 * log (q:ℝ)) := by ring
    _ ≤ (200:ℝ)^2 * (18 * log (2*(d:ℝ))^2) :=
      mul_le_mul_of_nonneg_left (size_log hm hq hd ht hc) (by norm_num)
    _ ≤ _ := by nlinarith only [sq_nonneg (log (2*(d:ℝ)))]

theorem special_linear (p : Matrix.SpecialLinearGroup n F →* S)
    {i j : n} (hij : i ≠ j) (hz : p (transvection hij 1) ≠ 1)
    (hs : Nat.card S ≤ Nat.card F^(200*Fintype.card n)^2) :
    ManySeparated S := by
  have hn : 2 ≤ Fintype.card n := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i,j,hij⟩⟩
  have hq : 2 ≤ Nat.card F := by
    let _ := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨I,_,g,hg,hgc⟩ := column_family F hij
  obtain ⟨J,_,f,hf,hft⟩ := torus_family F hij
  have hc : 0 < Nat.card I := (pow_pos (by omega : 0 < Nat.card F) _).trans_le hg
  rcases le_total (Nat.card J) (Nat.card I) with h|h
  · have : Nonempty I := Nat.card_pos_iff.mp hc |>.1
    exact through _ (row_mem hij 1) p hz g hgc (size hn hq hc (by omega) hg hs)
  have hc' := hc.trans_le h
  have : Nonempty J := Nat.card_pos_iff.mp hc' |>.1
  exact through _ (row_mem hij 1) p hz f hft (size hn hq hc' hf (hg.trans h) hs)

end LogRank.Separation
