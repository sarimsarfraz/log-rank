module

public import LogRank.GroupFourier.Moments

/-! A single translate pays for image loss and collisions simultaneously. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


variable {A' : Type} [Fintype A'] {H : Subgroup G} (Q : Table H A')

lemma packet_potential (f : G → ℂ) (s : Finset A) (g : G) :
    Q.potential (cut H g 1 (P.packet f s)) ≤
      (∑ a ∈ s, P.charge f a) + Q.magnitude (cut H g 1 (P.packet f s)) := by
  rw [potential, add_comm]
  refine add_le_add_left ?_ _
  rw [packet, map_sum]
  exact (Q.logWeight_sum _ _).trans (sum_le_sum fun a _ => P.charge_cut Q f a g 1)

lemma combined_potential (f : G → ℂ) (S : Finset A) (hs : S ⊆ P.active f)
    (hbad : ∀ a ∈ P.active f \ S, ¬ (P.rep a).Full H) (g : G) :
    Q.potential (cut H g 1 f) ≤ P.logWeight f +
      ∑ b ∈ S.image (P.shadow Q), Q.magnitude
        (cut H g 1 (P.packet f (S.filter fun a => P.shadow Q a = b))) := by
  let T := S.image (P.shadow Q)
  let D (b : A') := S.filter fun a => P.shadow Q a = b
  let R := P.active f \ S
  have partition {M : Type} [AddCommMonoid M] (w : A → M) :
      (∑ a ∈ R, w a) + ∑ b ∈ T, ∑ a ∈ D b, w a = ∑ a ∈ P.active f, w a := by
    have he : ∑ b ∈ T, ∑ a ∈ D b, w a = ∑ a ∈ S, w a :=
      sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (P.shadow Q) ha) _
    rw [he]
    exact sum_sdiff hs
  have hdecomp : P.packet f R + ∑ b ∈ T, P.packet f (D b) = f :=
    (partition (fun a => P.component a f)).trans (P.decomposition f)
  have hr : Q.potential (cut H g 1 (P.packet f R)) ≤ ∑ a ∈ R, P.charge f a := by
    rw [packet, map_sum]
    exact (Q.potential_sum _ _).trans (sum_le_sum fun a ha => P.charge_drop Q f a g 1 (hbad a ha))
  conv_lhs => rw [← hdecomp, map_add, map_sum]
  refine (Q.potential_add _ _).trans ((add_le_add hr
    ((Q.potential_sum _ _).trans (sum_le_sum fun b _ => P.packet_potential Q f (D b) g))).trans ?_)
  rw [sum_add_distrib, ← add_assoc, partition (P.charge f), P.logWeight_active]

theorem fold_estimate (f : G → ℂ) :
    ∃ F, P.Representatives H (P.active f) F ∧ ∃ g : G,
      2 * Q.potential (cut H g 1 f) + (∑ a ∈ P.active f \ F, P.weight f a) ≤
        2 * P.potential f := by
  let S := (P.active f).filter fun a => (P.rep a).Full H
  let T := S.image (P.shadow Q)
  let D (b : A') := S.filter fun a => P.shadow Q a = b
  have hs : S ⊆ P.active f := filter_subset _ _
  have good {a} (ha : a ∈ S) : (P.rep a).Full H := (mem_filter.mp ha).2
  have bad (a) (ha : a ∈ P.active f \ S) : ¬ (P.rep a).Full H :=
    fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
  have hh (b : A') : ∃ a, b ∈ T → a ∈ D b ∧ ∀ x ∈ D b, P.weight f x ≤ P.weight f a := by
    by_cases h : b ∈ T
    · obtain ⟨a,ha⟩ := (D b).exists_max_image (P.weight f)
        (filter_nonempty_iff.mpr (mem_image.mp h))
      exact ⟨a, fun _ => ha⟩
    exact ⟨P.triv, fun ht => (h ht).elim⟩
  choose pick hp using hh
  have hp' (b) (hb : b ∈ T) : pick b ∈ S ∧ P.shadow Q (pick b) = b :=
    mem_filter.mp (hp b hb).1
  have hinj : Set.InjOn pick T := by
    intro b hb c hc he
    exact (hp' b hb).2.symm.trans ((congrArg (P.shadow Q) he).trans (hp' c hc).2)
  have hF : T.image pick ⊆ P.active f :=
    image_subset_iff.mpr fun b hb => hs (hp' b hb).1
  refine ⟨T.image pick, ⟨hF, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact good (hp' b hb).1
  · intro a ha a' ha' he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha'
    have h := P.shadow_eq Q (good (hp' b hb).1) (good (hp' c hc).1) he
    rw [(hp' b hb).2, (hp' c hc).2] at h
    exact congrArg pick h
  have hsum (b) (hb : b ∈ T) :
      2 * (∑ g, Q.magnitude (cut H g 1 (P.packet f (D b)))) ≤
        (Fintype.card G : ℝ) * ((∑ a ∈ D b, P.weight f a) + P.weight f (pick b)) := by
    refine P.packet_first Q f (D b) b ?_ (pick b) (hp b hb).1
      ((P.weight_pos f _).mpr (hs (hp' b hb).1)) (hp b hb).2
    exact fun a ha => ⟨good (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  have ht := sum_le_sum hsum
  have hm : ∑ b ∈ T, ∑ a ∈ D b, P.weight f a = ∑ a ∈ S, P.weight f a :=
    sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (P.shadow Q) ha) _
  have hsel : ∑ b ∈ T, P.weight f (pick b) = ∑ a ∈ T.image pick, P.weight f a :=
    by rw [sum_image hinj]
  rw [← mul_sum, ← mul_sum, sum_add_distrib, hm, hsel, sum_comm] at ht
  have hl : ∑ a ∈ S, P.weight f a ≤ P.magnitude f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)
  have hsF := sum_sdiff (f := P.weight f) hF
  rw [← P.magnitude_active f] at hsF
  by_contra! hbad
  have hb (g : G) (_ : g ∈ univ) :
      (∑ a ∈ S, P.weight f a) + (∑ a ∈ T.image pick, P.weight f a) <
        2 * ∑ b ∈ T, Q.magnitude (cut H g 1 (P.packet f (D b))) := by
    have h := hbad g
    rw [potential] at h
    linarith only [h, hl, hsF, P.combined_potential Q f S hs bad g]
  have hlt := sum_lt_sum_of_nonempty univ_nonempty hb
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hlt
  exact ht.not_gt hlt

end LogRank.GroupEntropy.Table
