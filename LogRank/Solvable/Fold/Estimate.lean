module

public import LogRank.Solvable.Fold.Packets

/-!
# A restriction paying for both splitting and collisions

Each reducible restriction loses a full unit of weight. For irreducible
restrictions a heaviest label is kept in each class and the discarded
weight costs at least half a unit. The same translate works for both.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


variable {A' : Type} [Fintype A'] {H : Subgroup G} (Q : Table H A')

lemma degree_packet_potential (f : G → ℂ) (s : Finset A) (g : G) :
    Q.degreePotential (cut H g 1 (P.packet f s)) ≤
      (∑ a ∈ s, P.degreeCharge f a) + Q.magnitude (cut H g 1 (P.packet f s)) := by
  rw [degreePotential, add_comm]
  refine add_le_add_left ?_ _
  rw [packet, map_sum]
  exact (Q.degreeLog_sum _ _).trans (sum_le_sum fun a _ => P.degreeCharge_cut Q f a g 1)

lemma degree_combined_potential (f : G → ℂ) (hH : H.IsSubnormal) (S : Finset A) (hs : S ⊆ P.active f)
    (hbad : ∀ a ∈ P.active f \ S, ¬ ((P.rep a).restrict H).Scalar) (g : G) :
    Q.degreePotential (cut H g 1 f) ≤ P.degreeLog f +
      ∑ b ∈ S.image (P.degreeShadow Q), Q.magnitude
        (cut H g 1 (P.packet f (S.filter fun a => P.degreeShadow Q a = b))) := by
  let T := S.image (P.degreeShadow Q)
  let D (b : A') := S.filter fun a => P.degreeShadow Q a = b
  let R := P.active f \ S
  have partition {M : Type} [AddCommMonoid M] (w : A → M) :
      (∑ a ∈ R, w a) + ∑ b ∈ T, ∑ a ∈ D b, w a = ∑ a ∈ P.active f, w a := by
    have he : ∑ b ∈ T, ∑ a ∈ D b, w a = ∑ a ∈ S, w a :=
      sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (P.degreeShadow Q) ha) _
    rw [he]
    exact sum_sdiff hs
  have hdecomp : P.packet f R + ∑ b ∈ T, P.packet f (D b) = f :=
    (partition (fun a => P.component a f)).trans (P.decomposition f)
  have hr : Q.degreePotential (cut H g 1 (P.packet f R)) ≤ ∑ a ∈ R, P.degreeCharge f a := by
    rw [packet, map_sum]
    exact (Q.degreePotential_sum _ _).trans (sum_le_sum fun a ha => P.degreeCharge_drop Q f a g 1 hH (hbad a ha))
  conv_lhs => rw [← hdecomp, map_add, map_sum]
  refine (Q.degreePotential_add _ _).trans ((add_le_add hr
    ((Q.degreePotential_sum _ _).trans (sum_le_sum fun b _ => P.degree_packet_potential Q f (D b) g))).trans ?_)
  rw [sum_add_distrib, ← add_assoc, partition (P.degreeCharge f), P.degreeLog_active]

theorem degree_fold_strong (f : G → ℂ) (hH : H.IsSubnormal) :
    ∃ F, P.DegreeReps H (P.active f) F ∧ ∃ g : G,
      2 * Q.degreePotential (cut H g 1 f) + (∑ a ∈ P.active f \ F, P.weight f a) +
        (∑ a ∈ (P.active f).filter (fun a => ¬ ((P.rep a).restrict H).Scalar), P.weight f a) ≤
        2 * P.degreePotential f := by
  let S := (P.active f).filter fun a => ((P.rep a).restrict H).Scalar
  let T := S.image (P.degreeShadow Q)
  let D (b : A') := S.filter fun a => P.degreeShadow Q a = b
  have hs : S ⊆ P.active f := filter_subset _ _
  have good {a} (ha : a ∈ S) : ((P.rep a).restrict H).Scalar := (mem_filter.mp ha).2
  have bad (a) (ha : a ∈ P.active f \ S) : ¬ ((P.rep a).restrict H).Scalar :=
    fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
  have hh (b : A') : ∃ a, b ∈ T → a ∈ D b ∧ ∀ x ∈ D b, P.weight f x ≤ P.weight f a := by
    by_cases h : b ∈ T
    · obtain ⟨a,ha⟩ := (D b).exists_max_image (P.weight f)
        (filter_nonempty_iff.mpr (mem_image.mp h))
      exact ⟨a, fun _ => ha⟩
    exact ⟨P.triv, fun ht => (h ht).elim⟩
  choose pick hp using hh
  have hp' (b) (hb : b ∈ T) : pick b ∈ S ∧ P.degreeShadow Q (pick b) = b :=
    mem_filter.mp (hp b hb).1
  have hinj : Set.InjOn pick T := by
    intro b hb c hc he
    exact (hp' b hb).2.symm.trans ((congrArg (P.degreeShadow Q) he).trans (hp' c hc).2)
  have hF : T.image pick ⊆ P.active f :=
    image_subset_iff.mpr fun b hb => hs (hp' b hb).1
  refine ⟨T.image pick, ⟨hF, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact good (hp' b hb).1
  · intro a ha a' ha' he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha'
    have h := P.degreeShadow_eq Q (good (hp' b hb).1) (good (hp' c hc).1) he
    rw [(hp' b hb).2, (hp' c hc).2] at h
    exact congrArg pick h
  have hsum (b) (hb : b ∈ T) :
      2 * (∑ g, Q.magnitude (cut H g 1 (P.packet f (D b)))) ≤
        (Fintype.card G : ℝ) * ((∑ a ∈ D b, P.weight f a) + P.weight f (pick b)) := by
    refine P.degree_packet_first Q f (D b) b ?_ (pick b) (hp b hb).1
      ((P.weight_pos f _).mpr (hs (hp' b hb).1)) (hp b hb).2
    exact fun a ha => ⟨good (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  have ht := sum_le_sum hsum
  have hm : ∑ b ∈ T, ∑ a ∈ D b, P.weight f a = ∑ a ∈ S, P.weight f a :=
    sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (P.degreeShadow Q) ha) _
  have hsel : ∑ b ∈ T, P.weight f (pick b) = ∑ a ∈ T.image pick, P.weight f a :=
    by rw [sum_image hinj]
  rw [← mul_sum, ← mul_sum, sum_add_distrib, hm, hsel, sum_comm] at ht
  have hl := sum_filter_add_sum_filter_not (P.active f)
    (fun a => ((P.rep a).restrict H).Scalar) (P.weight f)
  rw [← P.magnitude_active f] at hl
  have hsF := sum_sdiff (f := P.weight f) hF
  rw [← P.magnitude_active f] at hsF
  by_contra! hbad
  have hb (g : G) (_ : g ∈ univ) :
      (∑ a ∈ S, P.weight f a) + (∑ a ∈ T.image pick, P.weight f a) <
        2 * ∑ b ∈ T, Q.magnitude (cut H g 1 (P.packet f (D b))) := by
    have h := hbad g
    rw [degreePotential] at h
    linarith only [h, hl, hsF, P.degree_combined_potential Q f hH S hs bad g]
  have hlt := sum_lt_sum_of_nonempty univ_nonempty hb
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hlt
  exact ht.not_gt hlt

theorem degree_fold_estimate (f : G → ℂ) (hH : H.IsSubnormal) :
    ∃ F, P.DegreeReps H (P.active f) F ∧ ∃ g : G,
      2 * Q.degreePotential (cut H g 1 f) + (∑ a ∈ P.active f \ F, P.weight f a) ≤
        2 * P.degreePotential f := by
  obtain ⟨F,hF,g,hg⟩ := P.degree_fold_strong Q f hH
  exact ⟨F,hF,g,(le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)).trans hg⟩

end LogRank.GroupEntropy.Table

