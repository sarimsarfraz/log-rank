module
public import LogRank.AltChart.Track
public import Mathlib.Data.ZMod.Basic

/-! Lift a small perfect permutation group using a single cyclic coordinate. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

variable [Finite T] {p : T →* Alt I α}

/-- The enumeration of a small group can be wholly arbitrary. -/
lemma small_perfect (hp : Function.Surjective p) (K : Subgroup (Alt I α))
    (hK : ⁅K,K⁆ = K) (hk : Nat.card K ≤ alphabet) (c : Marks I α → ℕ)
    (h : ∀ S, c S = 0 → K ≤ fixed S) : Covers p (K : Set (Alt I α)) c := by
  let _ : Finite (Alt I α) := Finite.of_surjective _ hp
  let _ := Fintype.ofFinite K
  let n := Nat.card K
  let _ : NeZero n := ⟨Nat.card_pos.ne'⟩
  let Γ := Multiplicative (ZMod n)
  let e : Γ ≃ K := Fintype.equivOfCardEq (by
    rw [Fintype.card_multiplicative,ZMod.card]
    exact Nat.card_eq_fintype_card)
  let L := residual (K.comap p)
  have hl : L.map p = K := by
    rw [show L = _ from rfl,residual_map,map_comap_eq_self_of_surjective hp,residual_eq hK]
  have hex (z : Γ) : ∃ t ∈ L, p t = (e z).val := mem_map.mp (hl.symm ▸ (e z).property :
    (e z).val ∈ L.map p)
  choose a ha he using hex
  refine ⟨Γ,inferInstance,inferInstance,a,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (show p (a z) ∈ K from (he z).symm ▸ (e z).property)
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩,(he _).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  intro S
  by_cases h₀ : c S = 0
  · refine ⟨fun _ => 1,.const _,fun z => ?_⟩
    rw [inv_one,one_mul]
    exact residual_mono (comap_mono (h S h₀)) (ha z)
  have hm : Fintype.card Γ ≤ alphabet := by
    rw [Fintype.card_multiplicative,ZMod.card]
    exact hk
  exact ⟨a,(Reads.one (MonoidHom.id Γ) hm a).weaken (Nat.one_le_iff_ne_zero.mpr h₀),
    fun x => by simp⟩

def coord (i : I) := MonoidHom.mulSingle (fun _ : I => alternatingGroup α) i

lemma switch (hp : Function.Surjective p) (i : I) (b : Finset α)
    (hb : 5 ≤ b.card) (hb' : b.card ≤ 8) :
    Covers p (((AA b).map (coord i)) : Set (Alt I α)) (fun S => (S i ∩ b).card) := by
  apply small_perfect hp
  · rw [← map_commutator,AA_perfect hb]
  · have hsub := Nat.card_le_card_of_surjective _ ((coord (α := α) i).subgroupMap_surjective (AA b))
    have hr := Nat.card_le_card_of_surjective _ (alternatingGroup.ofSubtype b).rangeRestrict_surjective
    refine (hsub.trans hr).trans ((alternatingGroup b).card_le_card_group.trans ?_)
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_coe]
    exact Nat.factorial_le hb'
  intro S h
  have hd := Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)
  rintro _ ⟨g,hg,rfl⟩
  apply mem_fixed.mpr
  intro j x hx
  by_cases hj : j = i
  · subst j
    simp only [coord,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same]
    exact Perm.notMem_support.mp fun he => disjoint_left.mp hd hx (mem_AA.mp hg he)
  simp [coord,hj]

end LogRank.AltChart
