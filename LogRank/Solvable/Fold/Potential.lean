module
public import LogRank.Solvable.Fold.Spec
public import LogRank.Solvable.Fold.Half
public import LogRank.GroupFourier.Rank

/-!
# Restriction costs for the degree potential

Translated restriction cannot increase the degree term. When a block
splits on a subnormal subgroup, its degree term alone pays the entire
potential of its restriction.
-/
@[expose] public section
noncomputable section
namespace LogRank.GroupEntropy.Table
open Interaction.Clifford Finset
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

lemma degreeCharge_nonneg (f : G → ℂ) (a : A) : 0 ≤ P.degreeCharge f a :=
  mul_nonneg (bits_nn (P.pos a)) (norm_nonneg _)

lemma degreeLog_active (f : G → ℂ) :
    P.degreeLog f = ∑ a ∈ P.active f, P.degreeCharge f a := by
  unfold degreeLog active
  rw [sum_filter_of_ne]
  intro a _ hn he
  apply hn
  rw [degreeCharge,weight,he,norm_zero,mul_zero]

lemma degreeLog_le {B : ℝ} {f : G → ℂ} (h : ∀ a ∈ P.active f, bits (P.dim a) ≤ B) :
    P.degreeLog f ≤ B * P.magnitude f := by
  rw [degreeLog_active,magnitude_active,mul_sum]
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (h a ha) (norm_nonneg _)

lemma magnitude_le_degreePotential (f : G → ℂ) : P.magnitude f ≤ P.degreePotential f :=
  le_add_of_nonneg_right (sum_nonneg fun a _ => P.degreeCharge_nonneg f a)

lemma degreePotential_le {B : ℝ} {f : G → ℂ}
    (h : ∀ a ∈ P.active f, 1 + bits (P.dim a) ≤ B) :
    P.degreePotential f ≤ B * P.magnitude f := by
  rw [degreePotential,degreeLog_active,magnitude_active,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [degreeCharge,← one_add_mul]
  exact mul_le_mul_of_nonneg_right (h a ha) (norm_nonneg _)

theorem degreePotential_le_rank (f : G → Bool) :
    P.degreePotential (value f) ≤ (1 + bits (productMatrix f).rank) * P.magnitude (value f) := by
  refine P.degreePotential_le fun a ha => add_le_add le_rfl ?_
  exact bits_mono (P.pos a)
    ((single_le_sum (f := P.dim) (fun _ _ => Nat.zero_le _) ha).trans (P.degree_le_real_rank f))

lemma degreeLog_sum {I : Type} (s : Finset I) (f : I → G → ℂ) :
    P.degreeLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P.degreeLog (f i) := by
  simp only [degreeLog,degreeCharge,weight,map_sum]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (bits_nn (P.pos a))

lemma degreePotential_sum {I : Type} (s : Finset I) (f : I → G → ℂ) :
    P.degreePotential (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P.degreePotential (f i) := by
  unfold degreePotential
  rw [sum_add_distrib]
  exact add_le_add (P.magnitude_sum_le _ _) (P.degreeLog_sum _ _)

lemma degreePotential_add (f t : G → ℂ) :
    P.degreePotential (f + t) ≤ P.degreePotential f + P.degreePotential t := by
  simpa using P.degreePotential_sum univ (fun b : Bool => if b then f else t)

variable {B : Type} [Fintype B] {H : Subgroup G} (Q : Table H B)

lemma cut_type {f : G → ℂ} {u v : G} {a : A} {b : B}
    (hb : b ∈ Q.active (cut H u v (P.component a f))) :
    b ∈ types Q (P.rep a) := by
  apply (mem_types Q _ _).mpr
  by_contra! hh
  apply (Q.mem_active _ _).mp hb
  refine (P.cut_gram Q u v a).vanish b ?_ (P.hat a f)
  simp [mixture,Nat.eq_zero_of_le_zero hh]

lemma degreeCharge_cut (f : G → ℂ) (a : A) (u v : G) :
    Q.degreeLog (cut H u v (P.component a f)) ≤ P.degreeCharge f a := by
  refine (Q.degreeLog_le (B := bits (P.dim a)) ?_).trans
    (mul_le_mul_of_nonneg_left (P.magnitude_cut_component Q f u v a) (bits_nn (P.pos a)))
  intro b hb
  have h := type_dim_le Q (P.rep a) (P.cut_type Q hb)
  rw [Fintype.card_fin] at h
  exact bits_mono (Q.pos b) h

lemma degreeCharge_drop (f : G → ℂ) (a : A) (u v : G)
    (hH : H.IsSubnormal) (ha : ¬ ((P.rep a).restrict H).Scalar) :
    Q.degreePotential (cut H u v (P.component a f)) ≤ P.degreeCharge f a := by
  refine (Q.degreePotential_le (B := bits (P.dim a)) ?_).trans
    (mul_le_mul_of_nonneg_left (P.magnitude_cut_component Q f u v a) (bits_nn (P.pos a)))
  intro b hb
  let _ : Nonempty (Fin (P.dim a)) := ⟨⟨0,P.pos a⟩⟩
  have h := Q.subnormal_dim_half (P.rep a) (scalar P a) hH ha (P.cut_type Q hb)
  rw [Fintype.card_fin] at h
  rw [← bits_two_mul (Q.pos b)]
  exact bits_mono (Nat.mul_pos (by decide) (Q.pos b)) h

theorem degreePotential_cut (f : G → ℂ) (u v : G) :
    Q.degreePotential (cut H u v f) ≤ P.degreePotential f := by
  unfold degreePotential
  refine add_le_add (P.magnitude_cut Q f u v) ?_
  conv_lhs => rw [← P.decomposition f,map_sum]
  exact (Q.degreeLog_sum _ _).trans ((sum_le_sum fun a _ =>
    P.degreeCharge_cut Q f a u v).trans_eq (P.degreeLog_active f).symm)

end LogRank.GroupEntropy.Table
