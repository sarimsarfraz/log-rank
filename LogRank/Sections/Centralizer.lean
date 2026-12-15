module
public import LogRank.Sections.Order

/-!
# Counting conjugation maps on a subgroup

For every subgroup L, knowing the conjugate of L and the images of
short generators determines the conjugation map on the whole of L.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

variable {L : Subgroup G}

lemma agree {W : Finset G} (hw : L ≤ closure (W : Set G)) {x y : G}
    (h : ∀ w ∈ W, MulAut.conj x w = MulAut.conj y w) :
    x⁻¹*y ∈ centralizer L := by
  have ht : L ≤ centralizer {x⁻¹*y} := by
    refine hw.trans ((closure_le _).mpr ?_)
    intro w hh
    rw [SetLike.mem_coe,mem_centralizer_singleton_iff]
    show w * (x⁻¹*y) = (x⁻¹*y) * w
    have he : MulAut.conj (x⁻¹*y) w = w := by
      rw [map_mul,MulAut.mul_apply,← h w hh,← MulAut.mul_apply,← map_mul,inv_mul_cancel,
        map_one]
      rfl
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at he
    exact he.symm
  exact mem_centralizer_iff.mpr fun w hw' => (mem_centralizer_singleton_iff.mp (ht hw')).eq

variable [Finite G]

lemma orbit_equiv (L : Subgroup G) (J : orbit L) : Nonempty (J.val ≃ L) := by
  rcases J with ⟨J,hJ⟩
  obtain ⟨g,rfl⟩ := mem_orbit.mp hJ
  exact ⟨((MulAut.conj g).subgroupMap L).symm.toEquiv⟩

lemma records (L : Subgroup G) {W : Finset G} (hs : (W : Set G) ⊆ L)
    (hw : L ≤ closure (W : Set G)) :
    (centralizer (L : Set G)).index ≤ (orbit L).card * Nat.card L ^ W.card := by
  let e (J : orbit L) := Classical.choice (orbit_equiv L J)
  let T (g : G) : orbit L := ⟨turn g L,mem_orbit.mpr ⟨g,rfl⟩⟩
  let V (g : G) (w : W) : (T g).val := ⟨MulAut.conj g w,⟨w,hs w.2,rfl⟩⟩
  let R (g : G) : orbit L × (W → L) := (T g,fun w => e (T g) (V g w))
  let F (a : G ⧸ centralizer (L : Set G)) := R a.out
  let decode (p : orbit L × (W → L)) (w : W) : G := ((e p.1).symm (p.2 w)).val
  have he (g : G) (w : W) : decode (R g) w = MulAut.conj g w := by
    change ((e (T g)).symm (e (T g) (V g w))).val = _
    rw [Equiv.symm_apply_apply]
  have hi : Function.Injective F := by
    intro a b hab
    have he' : R a.out = R b.out := hab
    have hg : a.out⁻¹ * b.out ∈ centralizer (L : Set G) := by
      refine agree hw fun w h => ?_
      simpa only [he] using congrArg (fun p => decode p ⟨w,h⟩) he'
    exact (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.mpr hg).trans
      (QuotientGroup.out_eq' b))
  have hb := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod,Nat.card_fun,
    show Nat.card (orbit L) = (orbit L).card by rw [Nat.card_eq_fintype_card,Fintype.card_coe],
    show Nat.card W = W.card by rw [Nat.card_eq_fintype_card,Fintype.card_coe]] at hb
  exact hb

lemma centralizer_bound (L : Subgroup G) :
    log ((centralizer (L : Set G)).index:ℝ) ≤
      log ((orbit L).card:ℝ) + 2 * log (Nat.card L:ℝ)^2 := by
  obtain ⟨W,hs,hg,hc⟩ := Interaction.Refine.relative_generators (bot_le : (⊥ : Subgroup G) ≤ L)
  rw [sup_bot_eq] at hg
  rw [relIndex_bot_left] at hc
  have ho : 0 < (orbit L).card := Finset.card_pos.mpr ⟨L,orbit_self _⟩
  refine (log_nat_mono index_pos (records L hs hg)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (Nat.cast_ne_zero.mpr ho.ne')
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')),log_pow]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    (Interaction.Refine.log_generator_count hc) (log_natCast_nonneg _)).trans_eq (by ring))

lemma centralizer_bound_normal (L : Subgroup G) [L.Normal] :
    log ((centralizer (L : Set G)).index:ℝ) ≤ 2 * log (Nat.card L:ℝ)^2 := by
  have he : orbit L = {L} := by
    ext K
    simp only [mem_orbit,turn_normal,mem_singleton]
    exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨1,h.symm⟩⟩
  simpa [he] using centralizer_bound L

end LogRank.Sections
