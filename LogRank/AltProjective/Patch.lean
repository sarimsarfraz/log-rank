module

public import LogRank.AltProjective.Transversal

/-!
# Patching local splittings over point stabilizers
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α] {s t : Finset α}
variable {E : Type} [Group E] {π : E →* alternatingGroup α} {a : α} {B : Finset α}
  {R : α → E} {g : alternatingGroup α}

/-- Combine the splitting on the stabilizer of a with a fixed transversal. -/
def patch (π : E →* alternatingGroup α) (a : α) (s : Finset α) (R : α → E)
    (x : alternatingGroup α) : E :=
  R (x • a) * pick π (AA (s.erase a)) ((π (R (x • a)))⁻¹ * x)

/-- For any generator g moving three letters, multiplication by its lift
takes each coset representative to the next one with precisely the correction
predicted by the stabilizer splitting. The comparison takes place on at most
ten letters. -/
lemma Cover.correct (c : Cover π) (tr : Transversal π a B R)
    (ha : a ∈ s) (hb : B ⊆ s.erase a) (hc : B.card = 5)
    (h₀ : Clean π (AA (s.erase a))) (hl : ∀ u ⊆ s, u.card ≤ 10 → Clean π (AA u))
    (hg : g ∈ AA s) (h3 : (g : Perm α).support.card = 3)
    {z : E} (hz : z ∈ derived π (AA (insert a B ∪ (g : Perm α).support))) (he : π z = g)
    {x : α} (hx : x ∈ s) :
    R (g • x) * pick π (AA (s.erase a)) ((π (R (g • x)))⁻¹ * g * π (R x)) = z * R x := by
  let v := insert a B ∪ (g : Perm α).support
  let u := insert x v
  have hb' := subset_erase.mp hb
  have hsub : u ⊆ s := insert_subset_iff.mpr
    ⟨hx,union_subset (insert_subset_iff.mpr ⟨ha,hb'.1⟩) (mem_AA.mp hg)⟩
  have hv : v ⊆ u := subset_insert _ _
  have hu : u.card ≤ 10 := by
    have h₁ : v.card ≤ 9 := (card_union_le _ _).trans (by
      rw [h3]; have := card_insert_le a B; omega)
    exact (card_insert_le _ _).trans (by omega)
  have hbu : B ⊆ u := (subset_insert a B).trans (subset_union_left.trans hv)
  have hau : a ∈ u := hv (mem_union_left _ (mem_insert_self _ _))
  have hxu : x ∈ u := mem_insert_self _ _
  have hgu : g ∈ AA u := mem_AA.mpr (subset_union_right.trans hv)
  have hp := AA_perfect (show 5 ≤ (s.erase a).card from hc ▸ card_le_card hb)
  have hq := AA_perfect (show 5 ≤ (u.erase a).card from
    hc ▸ card_le_card (subset_erase.mpr ⟨hbu,hb'.2⟩))
  have ht := tr.correction hau hbu hxu hgu
  have hle := AA_mono (erase_subset_erase a hsub)
  have hm := c.pick_mem hp h₀ hle hq ht
  have hk := derived_mono π (AA_mono (erase_subset a u)) hm
  have hw := derived_mono π (AA_mono hv) hz
  refine (hl _ hsub hu).eq (mul_mem (tr.mem hau hbu (AA_apply_mem hgu hxu)) hk)
    (mul_mem hw (tr.mem hau hbu hxu)) ?_
  rw [map_mul,map_mul,(c.pick_spec hp (hle ht)).2,he,← mul_assoc,mul_inv_cancel_left]

lemma Cover.extend (c : Cover π) (ha : a ∈ s) (hb : B ⊆ s.erase a) (hc : B.card = 5)
    (h₀ : Clean π (AA (s.erase a))) (hl : ∀ u ⊆ s, u.card ≤ 10 → Clean π (AA u)) :
    Clean π (AA s) := by
  obtain ⟨R,tr⟩ := c.transversal a hc.ge
  have hb' := (subset_erase.mp hb).1
  have hp := AA_perfect (show 5 ≤ (s.erase a).card from hc ▸ card_le_card hb)
  refine c.clean_of_compatible (patch π a s R) (fun x hx => ?_) (AA_three ?_)
  · rw [patch,map_mul,(c.pick_spec hp (tr.stabilizer ha hb' hx)).2,mul_inv_cancel_left]
  intro g hg h3
  let v := insert a B ∪ (g : Perm α).support
  have hv : 5 ≤ v.card := hc ▸ card_le_card ((subset_insert a B).trans subset_union_left)
  obtain ⟨z,hz,he⟩ := c.above (AA_perfect hv) (mem_AA.mpr (show (g:Perm α).support ⊆ v from
    subset_union_right))
  refine ⟨hg,z,fun y hy => ?_⟩
  have hya := AA_apply_mem hy ha
  have hf := c.correct tr ha hb hc h₀ hl hg h3 hz he hya
  have hm := c.pick_mul hp h₀ (tr.correction ha hb' hya hg) (tr.stabilizer ha hb' hy)
  rw [mul_assoc _ (π (R (y • a))),mul_inv_cancel_left,mul_assoc] at hm
  rw [patch,patch,mul_smul,hm,← mul_assoc,hf,mul_assoc]

/-- Local splittings on all groups of at most ten letters suffice.
This argument avoids a presentation of the alternating group. -/
theorem Cover.patch_all (c : Cover π) (hl : ∀ u ⊆ s, u.card ≤ 10 → Clean π (AA u)) :
    Clean π (AA s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.card ≤ 10
    · exact hl _ Subset.rfl hs
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    have h₅ : 5 ≤ (s.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq h₅
    exact c.extend ha hb hc (ih _ (erase_ssubset ha)
      (fun u hu => hl u (hu.trans (erase_subset a s)))) hl

end LogRank.AltProjective
