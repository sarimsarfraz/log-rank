module
public import LogRank.GroupSpec
public import LogRank.GroupProtocolSpec
public import LogRank.GroupFourier.Descent

/-! The image parameter is attained. Every table respects this bound. -/
@[expose] public section
noncomputable section
open scoped Classical
open Finset Real
namespace LogRank.GroupBranch

open GroupEntropy GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A]

def Controlled : GroupInvariant := fun B G _ _ f =>
  ∃ (A : Type) (_ : Fintype A) (P : Table G A), P.SmallImages (P.active (value f)) B

theorem inherited : Inherited Controlled := by
  rintro B _ G _ _ f ⟨A,_,P,h⟩ H u v
  refine ⟨Fin (tableSize H),inferInstance,unitaryTable H, ?_⟩
  have he : value (fun x : H => f (u * x * v)) = cut H u v (value f) := rfl
  rw [he]
  exact P.images_cut (unitaryTable H) u v h

variable (P : Table G A) (f : G → Bool)

lemma active_mem {a : A} (ha : a ∈ P.active (value f)) :
    P.imageSize a ∈ activeImageSizes f :=
  ⟨P.dim a, P.pos a, (P.rep a).mat, (P.rep a).inv, P.energy_one a, P.active_raw ha, rfl⟩

lemma active_nonempty : (P.active (value f)).Nonempty := by
  by_contra! he
  have h := P.magnitude_one f
  rw [P.magnitude_active, he, sum_empty] at h
  norm_num at h

lemma sizes_bdd : BddAbove (activeImageSizes f) := by
  refine ⟨Nat.card G, ?_⟩
  rintro n ⟨d,_,ρ,_,_,_,rfl⟩
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization ρ)
    Set.rangeFactorization_surjective

theorem sizes_max : IsGreatest (activeImageSizes f) (sSup (activeImageSizes f)) := by
  obtain ⟨a,ha⟩ := active_nonempty (unitaryTable G) f
  have h := active_mem _ f ha
  exact ⟨Nat.sSup_mem ⟨_,h⟩ (sizes_bdd f), fun _ h => le_csSup (sizes_bdd f) h⟩

lemma parameter_one : 1 ≤ imageParameter f := by
  obtain ⟨a,ha⟩ := active_nonempty (unitaryTable G) f
  have hp := ((unitaryTable G).imageSize_pos a).trans_le ((sizes_max f).2 (active_mem _ f ha))
  exact le_add_of_nonneg_right (bits_nn hp)

lemma parameter_images : P.SmallImages (P.active (value f)) (imageParameter f) := by
  intro a ha
  exact (bits_mono (P.imageSize_pos a) ((sizes_max f).2 (active_mem P f ha))).trans
    (le_add_of_nonneg_left zero_le_one)

end LogRank.GroupBranch
