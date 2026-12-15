module

public import LogRank.GroupFourier.Restriction

/-!
# A potential for the restriction process

The logarithmic term pays for a loss of image size. The ordinary weight
separately pays for collisions of good representations.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


def charge (f : G → ℂ) (a : A) := bits (P.imageSize a) * P.weight f a

def logWeight (f : G → ℂ) := ∑ a, P.charge f a

def potential (f : G → ℂ) := P.magnitude f + P.logWeight f

lemma charge_nonneg (f : G → ℂ) (a : A) : 0 ≤ P.charge f a :=
  mul_nonneg (bits_nn (P.imageSize_pos a)) (norm_nonneg _)

lemma logWeight_active (f : G → ℂ) : P.logWeight f = ∑ a ∈ P.active f, P.charge f a := by
  unfold logWeight active
  rw [sum_filter_of_ne]
  intro a _ hn he
  apply hn
  rw [charge, weight, he, norm_zero, mul_zero]

lemma logWeight_le {B : ℝ} {f : G → ℂ} (h : P.SmallImages (P.active f) B) :
    P.logWeight f ≤ B * P.magnitude f := by
  rw [logWeight_active, magnitude_active, mul_sum]
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (h a ha) (norm_nonneg _)

lemma magnitude_le_potential (f : G → ℂ) : P.magnitude f ≤ P.potential f :=
  le_add_of_nonneg_right (sum_nonneg fun a _ => P.charge_nonneg f a)

lemma logWeight_sum {I : Type} (s : Finset I) (f : I → G → ℂ) :
    P.logWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P.logWeight (f i) := by
  simp only [logWeight, charge, weight, map_sum]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (bits_nn (P.imageSize_pos a))

lemma potential_sum {I : Type} (s : Finset I) (f : I → G → ℂ) :
    P.potential (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P.potential (f i) := by
  unfold potential
  rw [sum_add_distrib]
  exact add_le_add (P.magnitude_sum_le _ _) (P.logWeight_sum _ _)

lemma potential_add (f t : G → ℂ) : P.potential (f + t) ≤ P.potential f + P.potential t := by
  simp only [potential, magnitude, logWeight, charge, weight, map_add]
  rw [add_add_add_comm (∑ a, ‖P.hat a f‖)]
  refine add_le_add ?_ ?_
  · rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => norm_add_le _ _
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (bits_nn (P.imageSize_pos a))

variable {A' : Type} [Fintype A'] {H : Subgroup G} (Q : Table H A')

lemma logWeight_cut_component (f : G → ℂ) (a : A) (u v : G) :
    Q.logWeight (cut H u v (P.component a f)) ≤
      bits ((P.rep a).restrict H).ker.index * P.weight f a := by
  refine (Q.logWeight_le (B := bits ((P.rep a).restrict H).ker.index) ?_).trans
    (mul_le_mul_of_nonneg_left (P.magnitude_cut_component Q f u v a) (bits_nn Subgroup.index_pos))
  exact fun b hb => bits_mono (Q.imageSize_pos b) (P.imageSize_cut_component Q hb)

lemma charge_cut (f : G → ℂ) (a : A) (u v : G) :
    Q.logWeight (cut H u v (P.component a f)) ≤ P.charge f a := by
  rw [charge, P.imageSize_eq]
  exact (P.logWeight_cut_component Q f a u v).trans
    (mul_le_mul_of_nonneg_right (bits_mono Subgroup.index_pos ((P.rep a).index_restrict_le H))
      (P.weight_nonneg _ _))

lemma charge_drop (f : G → ℂ) (a : A) (u v : G) (ha : ¬ (P.rep a).Full H) :
    Q.potential (cut H u v (P.component a f)) ≤ P.charge f a := by
  rw [charge, P.imageSize_eq, potential]
  refine (add_le_add (P.magnitude_cut_component Q f u v a)
    (P.logWeight_cut_component Q f a u v)).trans ?_
  have hh := bits_mono (Nat.mul_pos (by decide) Subgroup.index_pos)
    ((P.rep a).index_restrict_half H ha)
  rw [bits_two_mul Subgroup.index_pos] at hh
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right hh (P.weight_nonneg _ _)

end LogRank.GroupEntropy.Table
