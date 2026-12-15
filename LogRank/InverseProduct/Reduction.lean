module
public import LogRank.InverseProduct.Apply
public import LogRank.InverseProduct.Adjoin

/-! A rank-cubed reduction to the squares of the original maximal subgroups. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


open MixedAnd

lemma bit_pos (R : ℕ) : 0 < bits R := Nat.clog_pos (by decide) (by omega)

lemma pass_bound (R C : ℕ) :
    pass R (pass R (overhead R C)) ≤ 3 * 10^80 * (C+1) * (bits R)^25 := by
  let L := bits R
  have hl : 0 < L := bit_pos R
  have hu : L^25 ≤ (C+1)*L^25 := Nat.le_mul_of_pos_left _ (by omega)
  have hv : L^8 ≤ (C+1)*L^25 := (Nat.pow_le_pow_right hl (by decide : 8 ≤ 25)).trans hu
  calc
    _ = 10^60*((C+1)*L^16) + 2*10^80*L^25 + 10^30*L^8 := by
      unfold pass overhead cover
      dsimp only [L]
      ring
    _ ≤ 10^60*((C+1)*L^25) + 2*10^80*((C+1)*L^25) + 10^30*((C+1)*L^25) := by
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (by decide))))
        (Nat.mul_le_mul_left _ hu)) (Nat.mul_le_mul_left _ hv)
    _ = (10^60 + 2*10^80 + 10^30)*(C+1)*L^25 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem point_core (hm : Mixed) {S : Type} [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]
    (f : S → Bool) {C : ℕ} (hb : PointBudget f C) :
    Protocol (fun x y => f (x*y))
      (3 * 10^80 * (C+1) * (Nat.clog 2 (4+(table f).rank))^25) := by
  have h := outer (extend f) hm (extend_rank f) hb.adjoin
  have hp := (h.mono (pass_bound _ _)).precomp WithOne.coe WithOne.coe
  rw [bits,show 2 + ((table f).rank+2) = 4 + (table f).rank by omega] at hp
  exact hp

theorem point_reduction (hm : Mixed) : PointReduction := by
  intro S _ _ _ _ f C hb
  exact (point_core hm f hb).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem exact_cube (hm : Mixed) {S : Type} [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]
    (f : S → Bool) {C : ℕ} (hb : GroupBudget S ((table f).rank^3) C) :
    Protocol (fun x y => f (x*y))
      (10^81 * (C+1) * (Nat.clog 2 (4+(table f).rank))^25) :=
  point_reduction hm S f C (hb.point f le_rfl)

theorem core (hm : Mixed) {S : Type} [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]
    (f : S → Bool) {C : ℕ} (hb : GroupBudget S (((table f).rank+2)^3) C) :
    Protocol (fun x y => f (x*y))
      (3 * 10^80 * (C+1) * (Nat.clog 2 (4+(table f).rank))^25) :=
  point_core hm f (hb.point f (Nat.le_add_right _ _))

theorem reduction (hm : Mixed) : Reduction := by
  intro S _ _ _ _ f C _ hb
  exact (core hm f hb).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

lemma send_row {X Y : Type} [Fintype X] (g : X → Y → Bool) :
    Protocol g (1 + Nat.clog 2 (Fintype.card X)) := by
  let e := Fintype.equivFin X
  have h (i : Fin (Fintype.card X)) : Protocol (fun _ : X => g (e.symm i)) 1 :=
    Protocol.bob (g (e.symm i)) (fun b _ _ => b) 0 (fun _ => .leaf _ _)
  simpa only [Equiv.symm_apply_apply] using
    Protocol.select e (fun i _ => g (e.symm i)) h

theorem bounded (hm : Mixed) : Bounded := by
  intro S _ _ _ _ b hc f
  have hb : GroupBudget S (((table f).rank+2)^3) (2*b+1) := by
    intro e φ _
    apply (send_row (fun x y => φ (x*y))).mono
    rw [Fintype.card_prod,add_comm 1]
    refine Nat.add_le_add_right (Nat.clog_le_of_le_pow ?_) _
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (hc e) (hc e)
  apply (core hm f hb).mono
  apply Nat.mul_le_mul_right
  omega

theorem aperiodic (hm : Mixed) : Aperiodic := by
  intro S _ _ _ _ h f
  simpa only [mul_zero,zero_add,mul_one] using
    bounded hm S 0 (fun e => Fintype.card_le_one_iff_subsingleton.mpr (h e)) f

end LogRank.InverseProduct
