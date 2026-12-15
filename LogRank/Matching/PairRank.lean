module
public import LogRank.Matching.Polytope

/-! A dimension estimate from pairs of generators with three allowed correction vectors. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

namespace Contract


open Submodule

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module ℝ A] [Module ℝ B] [Module ℝ C]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]

lemma product_bound (U : Submodule ℝ (A × B)) (X : Set A) (Y : Set B)
    (hx : ∀ x ∈ X, (x,(0:B)) ∈ U) (hy : ∀ y ∈ Y, ((0:A),y) ∈ U) :
    finrank ℝ (span ℝ X) + finrank ℝ (span ℝ Y) ≤ finrank ℝ U := by
  have ha : span ℝ X ≤ U.comap (LinearMap.inl ℝ A B) := span_le.mpr fun x h => hx x h
  have hb : span ℝ Y ≤ U.comap (LinearMap.inr ℝ A B) := span_le.mpr fun y h => hy y h
  let f := (span ℝ X).subtype.prodMap (span ℝ Y).subtype
  have hf : ∀ z, f z ∈ U := by
    rintro ⟨x,y⟩
    have h₁ : (x.val,(0:B)) ∈ U := ha x.property
    have h₂ : ((0:A),y.val) ∈ U := hb y.property
    simpa [f] using U.add_mem h₁ h₂
  have hi : Function.Injective (f.codRestrict U hf) := by
    intro x y h
    have he : (x.1.val,x.2.val) = (y.1.val,y.2.val) := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  rw [← Module.finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective hi

lemma pair_bound (W : Submodule ℝ C) (f : C →ₗ[ℝ] A × B)
    (X : Set A) (Y : Set B) (q : Fin 3 → B)
    (hx : ∀ x ∈ X, ∃ i, (x,q i) ∈ W.map f)
    (hy : ∀ y ∈ Y, ∃ x ∈ X, (x,y) ∈ W.map f) :
    finrank ℝ (span ℝ X) + finrank ℝ (span ℝ Y) ≤ finrank ℝ W + 3 := by
  let Q (i : Fin 3) : A × B := (0,q i)
  let Z := span ℝ (Set.range Q)
  let U := W.map f ⊔ Z
  have hin : W.map f ≤ U := le_sup_left
  have hq : Z ≤ U := le_sup_right
  have ha (x : A) (h : x ∈ X) : (x,(0:B)) ∈ U := by
    obtain ⟨i,hi⟩ := hx x h
    have h₁ : ((0:A),q i) ∈ U := hq (subset_span (Set.mem_range_self i))
    simpa using U.sub_mem (hin hi) h₁
  have hb (y : B) (h : y ∈ Y) : ((0:A),y) ∈ U := by
    obtain ⟨x,hx',hi⟩ := hy y h
    simpa using U.sub_mem (hin hi) (ha x hx')
  apply (product_bound U X Y ha hb).trans
  have hz : finrank ℝ Z ≤ 3 := by
    exact (finrank_range_le_card (R := ℝ) Q).trans (Fintype.card_fin 3).le
  have hf := finrank_map_le f W
  have ht := finrank_sup_add_finrank_inf_eq (W.map f) Z
  unfold U
  omega

end Contract

end LogRank.Matching
