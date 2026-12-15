module
public import LogRank.Rounds

/-! From a single cheap constant coset to sparsity reduction on every coset. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace LogRank
variable {G : Type} [AddCommGroup G]

def ConstantBranch (Q : AddChar G ℂ → Prop) (f : G → Bool) (cost : ℝ) : Prop :=
  ∃ B : Finset (AddChar G ℂ), (∀ q ∈ B, Q q) ∧ (B.card : ℝ) ≤ cost ∧
    ∃ a : G, ∀ y, (∀ q ∈ B, q y = q a) → f y = f a

variable {Q : AddChar G ℂ → Prop} {f : G → Bool} {c c' : ℝ}

lemma ConstantBranch.of_constant (hc : 0 ≤ c) (hf : ∀ x, f x = f 0) : ConstantBranch Q f c :=
  ⟨∅, by simp, by simpa, 0, fun x _ => hf x⟩

lemma ConstantBranch.mono (h : ConstantBranch Q f c) (hc : c ≤ c') :
    ConstantBranch Q f c' := by
  obtain ⟨B, hB, hcost, h⟩ := h
  exact ⟨B, hB, hcost.trans hc, h⟩

lemma ConstantBranch.prepend (B : Finset (AddChar G ℂ)) (hB : ∀ q ∈ B, Q q) (a : G)
    (h : ConstantBranch (induced Q (ann B)) (slice f (ann B) a) c) :
    ConstantBranch Q f (B.card + c) := by
  obtain ⟨D, hD, hd, x, hx⟩ := h
  have hl (t : AddChar (ann B) ℂ) : ∃ q, t ∈ D → Q q ∧ res (ann B) q = t := by
    by_cases ht : t ∈ D
    · obtain ⟨q, hq⟩ := hD _ ht
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose l hl using hl
  refine ⟨B ∪ D.image l, ?_, ?_, a + x, ?_⟩
  · intro q hq
    rcases mem_union.mp hq with hq | hq
    · exact hB q hq
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
      exact (hl t ht).1
  · have hcard := (card_union_le B (D.image l)).trans (Nat.add_le_add_left card_image_le _)
    exact (Nat.cast_le.mpr hcard).trans (by rw [Nat.cast_add]; gcongr)
  · intro y hy
    have hm : y - a ∈ ann B := by
      apply answer_eq_iff.mp
      intro q hq
      rw [hy q (mem_union_left _ hq), AddChar.map_add_eq_mul, x.property q hq, mul_one]
    let z : ann B := ⟨y - a, hm⟩
    have hz : a + z.val = y := by simp [z]
    have hf := hx z (by
      intro t ht
      have he := hy (l t) (mem_union_right _ (mem_image_of_mem l ht))
      rw [← hz, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul] at he
      rw [← (hl t ht).2, res_apply, res_apply]
      exact mul_left_cancel₀ ((l t).val_isUnit a).ne_zero he)
    simpa only [slice, hz] using hf

variable [Fintype G]

lemma coeff_constant_zero {b : Bool} (hb : ∀ x, f x = b)
    {s : AddChar G ℂ} (hs : s ≠ 0) : coeff f s = 0 := by
  simp_rw [coeff, hb, ← mul_sum, ← map_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr hs]
  simp

/-- A singleton fiber cannot disappear. At most the zero character can
survive on a constant coset. -/
lemma count_restrictions_of_constant (H : AddSubgroup G) (a : G)
    (hf : ∀ x, slice f H a x = f a) :
    2 * ((support f).image (res H)).card ≤ sparsity f + 1 := by
  let T := (support f).image (res H)
  let F (t : AddChar H ℂ) := (support f).filter fun s => res H s = t
  have hc (t : AddChar H ℂ) (ht : t ∈ T) :
      2 ≤ (F t).card + if t = 0 then 1 else 0 := by
    obtain ⟨s, hs, hst⟩ := mem_image.mp ht
    have hmem : s ∈ F t := mem_filter.mpr ⟨hs, hst⟩
    have hpos := card_pos.mpr (show (F t).Nonempty from ⟨_, hmem⟩)
    split_ifs with he
    · omega
    by_contra! h
    obtain ⟨u, hu⟩ := card_eq_one.mp (show (F t).card = 1 by omega)
    rw [hu, mem_singleton] at hmem
    subst u
    have hz := coeff_constant_zero hf he
    rw [coeff_slice, show {w ∈ support f | res H w = t} = {s} from hu, sum_singleton] at hz
    exact mul_ne_zero (mem_support.mp hs) (s.val_isUnit a).ne_zero hz
  have hfib : (∑ t ∈ T, (F t).card) = sparsity f := by
    simp_rw [F, card_eq_sum_ones]
    rw [sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem (res H) hs)]
    simp [sparsity]
  have hsum := sum_le_sum hc
  rw [sum_add_distrib, hfib, sum_ite_eq', sum_const, smul_eq_mul, mul_comm] at hsum
  change 2 * T.card ≤ _
  split_ifs at hsum <;> omega

lemma ConstantBranch.step (h : ConstantBranch Q f c) (hr : 2 ≤ sparsity f) :
    ∃ B : Finset (AddChar G ℂ), (∀ q ∈ B, Q q) ∧ (B.card : ℝ) ≤ c ∧
      ∀ a, 8 * sparsity (slice f (ann B) a) ≤ 7 * sparsity f := by
  obtain ⟨B, hB, hc, a, ha⟩ := h
  have h := count_restrictions_of_constant (f := f) (ann B) a (by
    intro x
    exact ha _ fun q hq => by
      rw [AddChar.map_add_eq_mul, x.property q hq, mul_one])
  refine ⟨B, hB, hc, fun b => ?_⟩
  have hs : sparsity (slice f (ann B) b) ≤ ((support f).image (res (ann B))).card :=
    card_le_card (support_slice _ _ _)
  omega

end LogRank
