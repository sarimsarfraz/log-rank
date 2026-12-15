module
public import LogRank.Sections.Packing

/-!
# Bounding the number of commuting factors detected on a coset

If each factor has some commutator outside M, there are at most
twice log₂ [G:M] factors. Neither normality nor simplicity is needed.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

variable {M L A : Subgroup G} {s t u : Finset (Subgroup G)}

def Commutes (s : Finset (Subgroup G)) : Prop :=
  ∀ L ∈ s, ∀ K ∈ s, L ≠ K → L ≤ centralizer K

lemma Commutes.subset (hc : Commutes s) (ht : t ⊆ s) : Commutes t :=
  fun L hl K hk => hc L (ht hl) K (ht hk)

lemma Commutes.outside (hc : Commutes s) (ht : t ⊆ s) (hl : L ∈ s) (hn : L ∉ t) :
    Joined t ≤ centralizer L :=
  joined_le fun K hk => hc K (ht hk) L hl (fun he => hn (he ▸ hk))

lemma Commutes.disjoint (hc : Commutes s) (ht : t ⊆ s) (hu : u ⊆ s) (hd : Disjoint t u) :
    Joined t ≤ centralizer (Joined u) :=
  le_centralizer_iff.mpr (joined_le fun _ hk => le_centralizer_iff.mp
    (hc.outside ht (hu hk) (Finset.disjoint_left.mp hd.symm hk)))

lemma intersection_comm {x y z w : G} (h : x*z ∈ M) (h' : y*w ∈ M)
    (hz : y*z = z*y) (hw : x*w = w*x) (hzw : w*z = z*w) : ⁅x,y⁆ ∈ M := by
  have hz' : ⁅z,y*w⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (by
    rw [← mul_assoc,← hz,mul_assoc,← hzw,mul_assoc])
  have hw' : ⁅x,w⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr hw
  have hm := M.mul_mem (M.mul_mem (M.mul_mem h h') (M.inv_mem h)) (M.inv_mem h')
  change ⁅x*z,y*w⁆ ∈ M at hm
  rw [commutatorElement_mul_left_eq_conj_mul,hz',mul_one,mul_inv_cancel,one_mul,
    commutatorElement_mul_right_eq_mul_conj,hw',mul_one,mul_inv_cancel_right] at hm
  exact hm

theorem complementary (hc : Commutes s) (hm : ∀ L ∈ s, ¬ ⁅L,L⁆ ≤ M)
    (ht : t ⊆ s) (ha : ∀ L ∈ s \ t, ∀ x ∈ L, ∃ z ∈ Joined t, x*z ∈ M)
    (hu : u ⊆ s \ t) : Packed M u := by
  induction u using Finset.induction_on with
  | empty => exact packed_empty M
  | @insert L u hl ih =>
    obtain ⟨hL,hu⟩ := insert_subset_iff.mp hu
    have hs := (mem_sdiff.mp hL).1
    have hsub := hu.trans (sdiff_subset : s \ t ⊆ s)
    have hC := hc.outside hsub hs hl
    have hd : Disjoint t u :=
      Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hu h')).2 h
    have hD := hc.disjoint ht hsub hd
    have hn := mt Subgroup.commutator_le.mpr (hm L hs)
    push Not at hn
    obtain ⟨x,hx,y,hy,hn⟩ := hn
    obtain ⟨z,hz,hmz⟩ := ha L hL x hx
    refine (ih hu).insert hl hC hy ?_
    intro w hw hmw
    exact hn (intersection_comm hmz hmw
      (mem_centralizer_iff.mp (hc.outside ht hs (mem_sdiff.mp hL).2 hz) y hy)
      (mem_centralizer_iff.mp (hC hw) x hx)
      (mem_centralizer_iff.mp (hD hz) w hw))

theorem two_packings (hc : Commutes s) (hm : ∀ L ∈ s, ¬ ⁅L,L⁆ ≤ M) :
    ∃ t ⊆ s, Packed M t ∧ Packed M (s \ t) := by
  let T := s.powerset.filter (Packed M)
  have he : ∅ ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),packed_empty M⟩
  obtain ⟨t,ht,hmax⟩ := T.exists_max_image Finset.card ⟨_,he⟩
  obtain ⟨hs,hp⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp hs
  refine ⟨t,hs,hp,complementary hc hm hs ?_ le_rfl⟩
  intro L hL x hx
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hL
  by_contra! hh
  have hi : insert L t ∈ T := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hl,hs⟩),
      hp.insert hn (hc.outside hs hl hn) hx hh⟩
  have h := hmax _ hi
  rw [card_insert_of_notMem hn] at h
  omega

theorem coset_bound [Finite G] (hc : Commutes s) (hm : ∀ L ∈ s, ¬ ⁅L,L⁆ ≤ M) :
    (s.card:ℝ) ≤ 4 * log (M.index:ℝ) := by
  obtain ⟨t,ht,hp,hq⟩ := two_packings hc hm
  rw [← card_sdiff_add_card_eq_card ht,Nat.cast_add]
  linarith only [hp.size,hq.size]

end LogRank.Sections
