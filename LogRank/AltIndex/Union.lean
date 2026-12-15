module
public import LogRank.AltIndex.Packing
public import LogRank.AltTuple.Blocks

/-! Joining two supported alternating groups with three common points. -/
@[expose] public section
noncomputable section
namespace LogRank.AltIndex
open AltProjective Sections Equiv Finset Subgroup Real
open scoped Classical Pointwise commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]

theorem move {R S T : Finset α} (hr : R ⊆ T) (hs : S ⊆ T)
    (h₁ : R.card ≤ 3) (h₂ : 3 ≤ S.card) :
    ∃ g ∈ AA T, ∀ x ∈ R, (g:Perm α) x ∈ S := by
  obtain ⟨A,hR,hA,h3⟩ := exists_subsuperset_card_eq hr h₁ (h₂.trans (card_le_card hs))
  obtain ⟨B,hB,h3'⟩ := exists_subset_card_eq h₂
  let U := A.subtype (· ∈ T)
  let V := B.subtype (· ∈ T)
  have hU : U.card = 3 := by
    rw [show U = _ from rfl,card_subtype,filter_true_of_mem (fun _ h => hA h),h3]
  have hV : V.card = 3 := by
    unfold V
    rw [card_subtype,filter_true_of_mem (fun _ h => hs (hB h)),h3']
  obtain ⟨g,hg⟩ := AltTuple.conj_blocks (B := fun _ : Unit => U) (C := fun _ : Unit => V)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun _ => hU.trans hV.symm) (fun _ => (show 2 ≤ 3 by decide).trans hU.ge)
  refine ⟨alternatingGroup.ofSubtype T g,⟨g,rfl⟩,fun x hx => ?_⟩
  have hx' : (⟨x,hr hx⟩:T) ∈ U := mem_subtype.mpr (hR hx)
  have h : g • (⟨x,hr hx⟩:T) ∈ V := by
    rw [← hg ()]
    exact mem_smul_finset.mpr ⟨_,hx',rfl⟩
  rw [alternatingGroup.coe_ofSubtype,Perm.ofSubtype_apply_of_mem _ (hr hx)]
  exact hB (mem_subtype.mp h)

lemma conj_le {H : Subgroup (alternatingGroup α)} {W : Finset α} (hw : AA W ≤ H)
    (g : alternatingGroup α) (hg : ∀ k ∈ H, g * k * g⁻¹ ∈ H) : AA (g • W) ≤ H := by
  rw [← AA_conj,Subgroup.pointwise_smul_def]
  rintro _ ⟨k,hk,rfl⟩
  exact hg k (hw hk)

theorem union_le {H : Subgroup (alternatingGroup α)} {S T : Finset α}
    (hs : AA S ≤ H) (ht : AA T ≤ H) (hc : 3 ≤ (S ∩ T).card) : AA (S ∪ T) ≤ H := by
  apply AA_three
  intro x hx h3
  let R := (x:Perm α).support
  obtain ⟨g,hg,hm⟩ := move (R := R ∩ T) inter_subset_right inter_subset_right
    ((card_le_card inter_subset_left).trans h3.le) hc
  have hgs : g • R ⊆ S := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_smul_finset.mp hy
    by_cases hat : a ∈ T
    · exact (mem_inter.mp (hm a (mem_inter.mpr ⟨ha,hat⟩))).1
    have he : g • a = a := Perm.notMem_support.mp fun h => hat (mem_AA.mp hg h)
    rw [he]
    exact (mem_union.mp (mem_AA.mp hx ha)).resolve_right hat
  exact conj_le hs g⁻¹ (fun k hk => H.mul_mem (H.mul_mem (H.inv_mem (ht hg)) hk)
    (H.inv_mem (H.inv_mem (ht hg)))) (mem_AA.mpr (smul_finset_subset_iff.mp hgs))

end LogRank.AltIndex
