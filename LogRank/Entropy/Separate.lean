module

public import LogRank.Entropy.Mix

/-!
# Separating translates at small cost

A greedy family of large-affinity differences can be charged to the
entropy of the noise. We keep the law of its random subset sum as a
witness, avoiding any enumeration of the family.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] [AddCommGroup A] (w : Law A)

private def admiss (S : Finset A) (δ : ℝ) (B : Finset A) : Prop :=
  (∀ b ∈ B, ∃ x ∈ S, ∃ y ∈ S, b = x - y) ∧
  ∃ p : Law A, (∀ z, 0 < p z → z ∈ AddSubgroup.closure (B : Set A)) ∧
    (B.card : ℝ) * log 2 ≤ p.H ∧
    (w ⊛ p).H ≤ w.H + B.card * (log 2 - δ^2/2)

private theorem admiss_empty (S : Finset A) (δ : ℝ) : w.admiss S δ ∅ := by
  refine ⟨by simp,atom 0,?_,by simp,by simp⟩
  intro z hz
  by_cases h : z = 0
  · simp [h]
  simp [atom,h] at hz

private theorem admiss_insert {S B : Finset A} {δ : ℝ}
    (hB : w.admiss S δ B) (hδ : 0 ≤ δ)
    {g : A} (hd : ∃ x ∈ S, ∃ y ∈ S, g = x - y)
    (hg : g ∉ AddSubgroup.closure (B : Set A)) (ha : δ ≤ w.affinity g) :
    w.admiss S δ (insert g B) := by
  obtain ⟨hD,p,hp,hlo,hhi⟩ := hB
  have hgb : g ∉ B := fun h => hg (AddSubgroup.subset_closure (mem_coe.mpr h))
  have hs : AddSubgroup.closure (B : Set A) ≤
      AddSubgroup.closure (↑(insert g B) : Set A) :=
    AddSubgroup.closure_mono (coe_subset.mpr (subset_insert _ _))
  have hgs : g ∈ AddSubgroup.closure (↑(insert g B) : Set A) :=
    AddSubgroup.subset_closure (mem_coe.mpr (mem_insert_self _ _))
  refine ⟨?_,p.mix g,?_,?_,?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact hd
    exact hD b hb
  · intro z hz
    rcases (p.nn z).eq_or_lt with h|h
    · rw [mix_apply,← h,zero_add] at hz
      have he : 0 < p (z-g) := by linarith
      simpa using (AddSubgroup.closure (↑(insert g B) : Set A)).add_mem (hs (hp _ he)) hgs
    exact hs (hp z h)
  · have hdis : ∀ z, p z = 0 ∨ p (z-g) = 0 := by
      intro z
      by_contra! h
      apply hg
      have hz := hp z (lt_of_le_of_ne (p.nn z) (Ne.symm h.1))
      have hz' := hp (z-g) (lt_of_le_of_ne (p.nn (z-g)) (Ne.symm h.2))
      simpa using (AddSubgroup.closure (B : Set A)).sub_mem hz hz'
    rw [card_insert_of_notMem hgb,Nat.cast_add,Nat.cast_one,p.H_mix_of_disjoint g hdis]
    linarith
  · rw [card_insert_of_notMem hgb,Nat.cast_add,Nat.cast_one,conv_mix]
    have hh := pow_le_pow_left₀ hδ ha 2
    linarith [p.mix_increment w g,w.H_mix_le g]

theorem cover_affinity (S : Finset A) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ B : Finset A, (∀ b ∈ B, ∃ x ∈ S, ∃ y ∈ S, b = x - y) ∧
      (B.card : ℝ) * δ^2 ≤ 2 * w.H ∧
      ∀ x ∈ S, ∀ y ∈ S, δ ≤ w.affinity (x-y) →
        x - y ∈ AddSubgroup.closure (B : Set A) := by
  let family := univ.filter (w.admiss S δ)
  have hne : family.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,w.admiss_empty S δ⟩⟩
  obtain ⟨B,hB,hmax⟩ := family.exists_max_image Finset.card hne
  have h := (mem_filter.mp hB).2
  refine ⟨B,h.1,?_,?_⟩
  · obtain ⟨p,_,hlo,hhi⟩ := h.2
    linarith [w.H_conv_ge p]
  · intro x hx y hy ha
    by_contra hg
    have hm := hmax (insert (x-y) B) (mem_filter.mpr ⟨mem_univ _,
      w.admiss_insert h hδ ⟨x,hx,y,hy,rfl⟩ hg ha⟩)
    have hgb : x-y ∉ B := fun e => hg (AddSubgroup.subset_closure (mem_coe.mpr e))
    rw [card_insert_of_notMem hgb] at hm
    omega

/-- A high-mass set of labels whose translates of w are pairwise separated. -/
theorem separate (p : Law A) (μ : A → ℝ) {S : Finset A} {K C δ : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hdom : ∀ x, p x ≤ C * μ x) (hnf : NoFold μ S K) :
    ∃ F : Finset A, F ⊆ S ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → w.affinity (y-x) ≤ δ) ∧
      (∑ x ∈ S \ F, p x) * (K * δ^2) ≤ 2 * C * w.H := by
  obtain ⟨B,hB,hcard,hcover⟩ := w.cover_affinity S hδ
  obtain ⟨F,hFS,hsep,hmass⟩ := hnf B hB
  refine ⟨F,hFS,?_,?_⟩
  · intro x hx y hy hxy
    by_contra! h
    exact hxy (hsep y hy x hx (hcover y (hFS hy) x (hFS hx) h.le)).symm
  · have h : (∑ x ∈ S \ F, p x) ≤ C * ((B.card : ℝ) / K) := by
      calc
        _ ≤ ∑ x ∈ S \ F, C * μ x := sum_le_sum fun x _ => hdom x
        _ = C * ∑ x ∈ S \ F, μ x := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hmass hC
    calc
      _ ≤ C * ((B.card : ℝ) / K) * (K * δ^2) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg hK.le (sq_nonneg _))
      _ = C * ((B.card : ℝ) * δ^2) := by field_simp
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hcard hC]

end LogRank.Entropy.Law
