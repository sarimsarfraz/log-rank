module
public import LogRank.Solvable.Fold.Potential

/-!
# The irreducible restriction of a good label

A class of good labels restricts to a single character. Averaging
the squared weight of the combined coefficient over translates
recovers exactly the sum of the original squared weights.
-/
@[expose] public section
noncomputable section
namespace LogRank.GroupEntropy.Table
open Interaction.Clifford Finset
open scoped ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)
variable {A' : Type} [Fintype A'] {H : Subgroup G} (Q : Table H A')

lemma scalar_energy {a : A} (h : ((P.rep a).restrict H).Scalar) :
    ∑ g : H, ((P.rep a).restrict H).chi g * conj (((P.rep a).restrict H).chi g) =
      (Fintype.card H:ℂ) := by
  let _ : Nonempty (Fin (P.dim a)) := ⟨⟨0,P.pos a⟩⟩
  exact h.energy

def degreeShadow (a : A) : A' :=
  if h : ((P.rep a).restrict H).Scalar then
    (Q.exists_label ((P.rep a).restrict H) (P.scalar_energy h)).choose
  else Q.triv

lemma degreeShadow_chi {a : A} (h : ((P.rep a).restrict H).Scalar) :
    ((P.rep a).restrict H).chi = Q.chi (P.degreeShadow Q a) := by
  rw [degreeShadow,dite_eq_left h]
  exact (Q.exists_label ((P.rep a).restrict H) (P.scalar_energy h)).choose_spec

lemma degreeShadow_dim {a : A} (h : ((P.rep a).restrict H).Scalar) :
    P.dim a = Q.dim (P.degreeShadow Q a) := by
  have he := congrFun (P.degreeShadow_chi Q h) 1
  rw [URep.chi_one,Fintype.card_fin,Q.chi_one] at he
  exact_mod_cast he

lemma degreeShadow_eq {a b : A} (ha : ((P.rep a).restrict H).Scalar)
    (hb : ((P.rep b).restrict H).Scalar) (he : ∀ g ∈ H, P.chi a g = P.chi b g) :
    P.degreeShadow Q a = P.degreeShadow Q b := by
  apply Q.chi_injective
  rw [← P.degreeShadow_chi Q ha,← P.degreeShadow_chi Q hb]
  exact funext fun g => he g g.property

lemma degreeShadow_support {a : A} (ha : ((P.rep a).restrict H).Scalar)
    {b : A'} (hb : b ≠ P.degreeShadow Q a) (f : G → ℂ) (u v : G) :
    Q.hat b (cut H u v (P.component a f)) = 0 := by
  by_contra hn
  have ht := P.cut_type Q ((Q.mem_active _ _).mpr hn)
  have hm := (mem_types Q _ _).mp ht
  apply hb
  exact Q.chi_injective ((Q.constituent _ (P.scalar_energy ha) hm).symm.trans
    (P.degreeShadow_chi Q ha))

lemma degree_packet_second (f : G → ℂ) (s : Finset A) (b : A')
    (hs : ∀ a ∈ s, ((P.rep a).restrict H).Scalar ∧ P.degreeShadow Q a = b) :
    ∑ g, Q.magnitude (cut H g 1 (P.packet f s)) ^ 2 =
      (Fintype.card G : ℝ) * ∑ a ∈ s, P.weight f a ^ 2 := by
  have hdim (a) (ha : a ∈ s) : P.dim a = Q.dim b :=
    (P.degreeShadow_dim Q (hs a ha).1).trans (congrArg Q.dim (hs a ha).2)
  have pure (g : G) (c : A') (hc : c ≠ b) :
      Q.hat c (cut H g 1 (P.packet f s)) = 0 := by
    rw [packet, map_sum, map_sum]
    refine sum_eq_zero fun a ha => P.degreeShadow_support Q (hs a ha).1 ?_ _ _ _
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

lemma degree_packet_first (f : G → ℂ) (s : Finset A) (b : A')
    (hs : ∀ a ∈ s, ((P.rep a).restrict H).Scalar ∧ P.degreeShadow Q a = b)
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
    P.degree_packet_second Q f s b hs
  rw [he] at h
  apply le_of_mul_le_mul_left _ hM
  change M * (2 * ∑ g, Z g) ≤ M * ((Fintype.card G : ℝ) * (M + P.weight f a))
  linarith only [h, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]

end LogRank.GroupEntropy.Table

