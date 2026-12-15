module
public import LogRank.Interaction.Orbit.Volume

/-!
# Simultaneous detection on a transitive orbit

For stable H the points in the coset of a chosen base point form
one block. Whenever a missing low-cost difference is added with all
its translates, two disjoint translates of the block become part of
the enlarged block. This gives a single small stable subgroup
containing all low-cost differences, without naming a stabilizer.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Finset Real
open scoped Classical

variable {Q V : Type} [Group Q] [AddCommGroup V] [Fintype V]
    (ρ : Q →* AddMonoid.End V) (x : V) {X : Finset V} {q d : ℝ}

namespace Orbit

def block (X : Finset V) (H : AddSubgroup V) := X.filter fun y => y-x ∈ H

omit [Fintype V] in
@[simp] theorem mem_block {H : AddSubgroup V} {y : V} :
    y ∈ block x X H ↔ y ∈ X ∧ y-x ∈ H := by simp [block]

omit [Fintype V] in
theorem block_nonempty (hx : x ∈ X) (H : AddSubgroup V) : (block x X H).Nonempty :=
  ⟨x, (mem_block x).mpr ⟨hx,by simp⟩⟩

omit [Fintype V] in
theorem act_mem (hX : ∀ y, y ∈ X ↔ ∃ g, ρ g x = y)
    {y : V} (hy : y ∈ X) (g : Q) : ρ g y ∈ X := by
  obtain ⟨k,rfl⟩ := (hX y).mp hy
  exact (hX _).mpr ⟨g*k,act_mul ρ _ _ _⟩

omit [Fintype V] in
theorem block_growth (hX : ∀ y, y ∈ X ↔ ∃ g, ρ g x = y)
    {H : AddSubgroup V} (hs : Stable ρ H) (g : Q) (hg : ρ g x - x ∉ H) :
    2 * (block x X H).card ≤ (block x X (H ⊔ orbitSpan ρ (ρ g x - x))).card := by
  let S := block x X H
  let T := S.image (ρ g)
  let J := orbitSpan ρ (ρ g x - x)
  have ht : T.card = S.card := card_image_of_injective S (act_injective ρ g)
  have hu : S ∪ T ⊆ block x X (H ⊔ J) := by
    intro y hy
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨hy,hh⟩ := (mem_block x).mp hy
      exact (mem_block x).mpr ⟨hy,(show H ≤ H ⊔ J from le_sup_left) hh⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hz,hz'⟩ := (mem_block x).mp hz
    refine (mem_block x).mpr ⟨act_mem ρ x hX hz g,?_⟩
    have hh := hs g _ hz'
    rw [map_sub] at hh
    exact AddSubgroup.mem_sup.mpr ⟨_,hh,_,self_mem_orbitSpan ρ _,sub_add_sub_cancel _ _ _⟩
  have hdis : Disjoint S T := by
    refine disjoint_left.mpr ?_
    intro y hy ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have hh := hs g _ ((mem_block x).mp hz).2
    rw [map_sub] at hh
    exact hg (by simpa using H.sub_mem ((mem_block x).mp hy).2 hh)
  have h := card_le_card hu
  rw [card_union_of_disjoint hdis,ht,← two_mul] at h
  exact h

theorem log_growth (hq : 0 ≤ q) {a b : ℕ} (ha : 0 < a) (hab : 2*a ≤ b) :
    2*q*log (a:ℝ) + q ≤ 2*q*log (b:ℝ) := by
  have ha' := Nat.cast_pos (α := ℝ) |>.mpr ha
  have hl := log_le_log (show 0 < 2*(a:ℝ) by positivity)
    (show 2 * (a:ℝ) ≤ b by exact_mod_cast hab)
  rw [log_mul (by norm_num) ha'.ne'] at hl
  have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hg : log (a:ℝ) + 1/2 ≤ log (b:ℝ) := by linarith
  linarith only [mul_le_mul_of_nonneg_left hg hq]

theorem detect_base (hq : 0 ≤ q) (hX : ∀ y, y ∈ X ↔ ∃ g, ρ g x = y) :
    ∃ H : AddSubgroup V, Stable ρ H ∧ volume H ≤ 2*q*log (X.card:ℝ) ∧
      ∀ g, orbitCost ρ (ρ g x - x) ≤ q → ρ g x - x ∈ H := by
  let _ : Fintype (AddSubgroup V) := Fintype.ofInjective
    (fun H => (H : Set V)) SetLike.coe_injective
  let count (H : AddSubgroup V) := (block x X H).card
  let B := univ.filter fun H => Stable ρ H ∧ volume H ≤ 2*q*log (count H:ℝ)
  have hx : x ∈ X := (hX x).mpr ⟨1,act_one ρ x⟩
  have hp (H) : 0 < count H := Finset.card_pos.mpr (block_nonempty x hx H)
  have hb : B.Nonempty := by
    refine ⟨⊥,mem_filter.mpr ⟨mem_univ _,stable_bot ρ,?_⟩⟩
    rw [volume_bot]
    exact mul_nonneg (mul_nonneg zero_le_two hq) (log_nonneg (Nat.one_le_cast.mpr (hp _)))
  obtain ⟨H,hH,hmax⟩ := B.exists_max_image count hb
  obtain ⟨hs,hv⟩ := (mem_filter.mp hH).2
  refine ⟨H,hs,hv.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr (hp _))
      (Nat.cast_le.mpr (card_filter_le _ _))) (mul_nonneg zero_le_two hq)
  intro g hg
  by_contra hmissing
  let J := orbitSpan ρ (ρ g x - x)
  have hgrow : 2 * count H ≤ count (H ⊔ J) := block_growth ρ x hX hs g hmissing
  have hu : H ⊔ J ∈ B := mem_filter.mpr ⟨mem_univ _,
    hs.sup (stable_orbitSpan ρ _),
    (volume_subadd H J).trans ((add_le_add hv hg).trans (log_growth hq (hp H) hgrow))⟩
  have := hmax _ hu
  have := hp H
  omega

end Orbit

/-- A single invariant detector chosen from the orbit and the budget alone. -/
theorem detect (hq : 0 ≤ q) (hX : ∀ y, y ∈ X ↔ ∃ g, ρ g x = y)
    (hcard : (X.card:ℝ) ≤ d) :
    ∃ H : AddSubgroup V, Stable ρ H ∧ log (Nat.card H:ℝ) ≤ 2*q*log d ∧
      ∀ y ∈ X, ∀ z ∈ X, orbitCost ρ (z-y) ≤ q → z-y ∈ H := by
  obtain ⟨H,hs,hv,h⟩ := Orbit.detect_base ρ x hq hX
  have hx : x ∈ X := (hX x).mpr ⟨1,act_one ρ x⟩
  refine ⟨H,hs,hv.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (log_le_log
      (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,hx⟩)) hcard) (mul_nonneg zero_le_two hq)
  intro y hy z hz hc
  obtain ⟨g,rfl⟩ := (hX _).mp hy
  obtain ⟨k,rfl⟩ := (hX _).mp hz
  have he : ρ g⁻¹ (ρ k x - ρ g x) = ρ (g⁻¹*k) x - x := by
    rw [map_sub,act_inv,act_mul]
  have hm : ρ g⁻¹ (ρ k x - ρ g x) ∈ H := by
    rw [he]
    exact h _ (by rw [← he,orbitCost_eq]; exact hc)
  simpa using hs g _ hm

end LogRank.Interaction
