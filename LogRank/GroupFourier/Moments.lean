module

public import LogRank.GroupFourier.Shadow

/-!
# Second moment of a merged class of good labels

The pure energy formula on the subgroup converts the new weight into a
sum of pointwise squares. Averaging the translate recovers the energy on
the original group, where cross terms vanish.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


variable {A' : Type} [Fintype A'] {H : Subgroup G} (Q : Table H A')

lemma cut_second (H : Subgroup G) (t : G → ℂ) :
    ∑ g : G, ∑ x : H, ‖cut H g 1 t x‖ ^ 2 =
      (Fintype.card H : ℝ) * ∑ y, ‖t y‖ ^ 2 := by
  rw [sum_comm]
  have he (x : H) : ∑ g : G, ‖cut H g 1 t x‖ ^ 2 = ∑ y, ‖t y‖ ^ 2 := by
    simp only [cut_apply, mul_one]
    exact Equiv.sum_comp (Equiv.mulRight (x:G)) fun y => ‖t y‖ ^ 2
  simp only [he, sum_const, card_univ, nsmul_eq_mul]

def packet (f : G → ℂ) (s : Finset A) := ∑ a ∈ s, P.component a f

lemma packet_second (f : G → ℂ) (s : Finset A) (b : A')
    (hs : ∀ a ∈ s, (P.rep a).Full H ∧ P.shadow Q a = b) :
    ∑ g, Q.magnitude (cut H g 1 (P.packet f s)) ^ 2 =
      (Fintype.card G : ℝ) * ∑ a ∈ s, P.weight f a ^ 2 := by
  have hdim (a) (ha : a ∈ s) : P.dim a = Q.dim b :=
    (P.shadow_dim Q (hs a ha).1).trans (congrArg Q.dim (hs a ha).2)
  have pure (g : G) (c : A') (hc : c ≠ b) :
      Q.hat c (cut H g 1 (P.packet f s)) = 0 := by
    rw [packet, map_sum, map_sum]
    refine sum_eq_zero fun a ha => P.shadow_support Q (hs a ha).1 ?_ _ _ _
    rwa [(hs a ha).2]
  have hG : ∑ y, ‖P.packet f s y‖ ^ 2 =
      (Fintype.card G : ℝ) / Q.dim b ^ 2 * ∑ a ∈ s, P.weight f a ^ 2 := by
    simp only [packet, Finset.sum_apply]
    rw [P.energy_components, mul_sum]
    exact sum_congr rfl fun a ha => by rw [P.component_energy, hdim a ha]
  have h := cut_second H (P.packet f s)
  simp_rw [fun g => Q.pure_energy b (pure g)] at h
  rw [← mul_sum, hG] at h
  have hd := Q.dim_pos b
  apply mul_left_cancel₀ (by positivity : (Fintype.card H : ℝ) / Q.dim b ^ 2 ≠ 0)
  rw [h]
  ring

lemma packet_first (f : G → ℂ) (s : Finset A) (b : A')
    (hs : ∀ a ∈ s, (P.rep a).Full H ∧ P.shadow Q a = b)
    (a : A) (ha : a ∈ s) (hp : 0 < P.weight f a)
    (hm : ∀ t ∈ s, P.weight f t ≤ P.weight f a) :
    2 * (∑ g, Q.magnitude (cut H g 1 (P.packet f s))) ≤
      (Fintype.card G : ℝ) * ((∑ t ∈ s, P.weight f t) + P.weight f a) := by
  let M := ∑ t ∈ s, P.weight f t
  let Z (g : G) := Q.magnitude (cut H g 1 (P.packet f s))
  have hM : 0 < M := hp.trans_le (single_le_sum (fun t _ => P.weight_nonneg f t) ha)
  have hh : ∑ t ∈ s, P.weight f t ^ 2 ≤ M * P.weight f a := by
    rw [show M = ∑ t ∈ s, P.weight f t from rfl, sum_mul]
    exact sum_le_sum fun t ht => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hm t ht) (P.weight_nonneg f t)
  have hz (g) : 2 * M * Z g ≤ Z g ^ 2 + M ^ 2 := by nlinarith [sq_nonneg (Z g - M)]
  have h := sum_le_sum (s := univ) fun g _ => hz g
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  have he : ∑ g, Z g ^ 2 = (Fintype.card G : ℝ) * ∑ t ∈ s, P.weight f t ^ 2 :=
    P.packet_second Q f s b hs
  rw [he] at h
  apply le_of_mul_le_mul_left _ hM
  change M * (2 * ∑ g, Z g) ≤ M * ((Fintype.card G : ℝ) * (M + P.weight f a))
  linarith only [h, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]

end LogRank.GroupEntropy.Table
