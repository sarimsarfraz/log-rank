module
public import LogRank.Coordinate.Diagonal
public import LogRank.AltChart.Fits
public import LogRank.UnitaryBasis

/-! One restriction step. The exponent is independent of the number of layers. -/
@[expose] public section
noncomputable section
namespace LogRank.Layers
open AltChart AltSlots GroupEntropy Interaction.Clifford Chief Charts Coordinate Finset
open scoped Classical Matrix

variable {G H Γ ι A : Type} [Group G] [Group H] [Group Γ]
  [Fintype G] [Fintype H] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype A]

variable {N : Subgroup H} (P : Table N A) (U : URep H ι)

lemma reconstruct (x : H) (y : N) (C : ∀ u, Copies P U u) :
    U.mat (x * (y:H)) = ∑ u ∈ types P U, ∑ j,
      (U.mat x * (C u).J j) * (P.rep u).mat y * ((C u).J j)ᴴ := by
  calc
    _ = U.mat (x * (y:H)) * ∑ u ∈ types P U, ∑ j, (C u).J j * ((C u).J j)ᴴ := by
      rw [Copies.sum_all,Matrix.mul_one]
    _ = _ := by
      rw [map_mul,Matrix.mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [Matrix.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← Matrix.mul_assoc,Matrix.mul_assoc (U.mat x),(C u).intertwines,
        ← Matrix.mul_assoc]

lemma charge_types (n : ℕ) :
    ∑ u ∈ types P U, P.multiplicity (U.restrict N) u *
      (P.dim u * (Fintype.card ι)^n) ≤ (Fintype.card ι)^(n+1) := by
  simp_rw [← mul_assoc]
  rw [← sum_mul,pow_succ']
  exact Nat.mul_le_mul_right _
    ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans_eq
      (dimension_sum P (U.restrict N)))

lemma step {n : ℕ} (d : Γ → H) (y : Γ → N)
    (hd : ∀ u ∈ types P U, ∃ w, (∀ j,
      Width (fun z => U.mat (d z) * (copies P U u).J j) w) ∧
        w * (P.dim u)^n ≤ (Fintype.card ι)^n)
    (hy : ∀ u ∈ types P U, Width (fun z => (P.rep u).mat (y z)) ((P.dim u)^(n+1))) :
    Width (fun z => U.mat (d z * (y z:H))) ((Fintype.card ι)^(n+1)) := by
  have he := funext fun z => reconstruct P U (d z) (y z) (copies P U)
  rw [he]
  apply width_mono _ (charge_types P U n)
  apply Width.sum
  intro u hu
  obtain ⟨w,hw,hb⟩ := hd u hu
  have h := width_sum (fun j z =>
    (U.mat (d z) * (copies P U u).J j) * (P.rep u).mat (y z) * ((copies P U u).J j)ᴴ)
    (fun j => ((hw j).same_mul (hy u hu)).right _)
  rw [Fintype.card_fin] at h
  refine width_mono h (Nat.mul_le_mul_left _ ?_)
  rw [pow_succ',mul_left_comm]
  exact Nat.mul_le_mul_left _ hb

end LogRank.Layers
