module
public import LogRank.MixedAnd.PrivateDegree.Rank
public import Mathlib.Data.Sym.Card

/-!
# Low-rank disjointness selectors

A set of p forbidden coordinates gives a degree-p polynomial with
these roots. Evaluate it at each of d slots listing a label set,
repeating entries if necessary. The product detects disjointness.
Its expansion groups the products of polynomial coefficients by their
multiset of degrees. This gives the binomial count directly.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset TwoThirds
open scoped Classical

variable {I A B : Type} {d p : ℕ}

def slots (d p : ℕ) := min ((p+d).choose d) ((p+1)^d)

private def profile (f : Fin d → Fin (p+1)) : Sym (Fin (p+1)) d :=
  ⟨(univ : Finset (Fin d)).val.map f,by simp⟩

private lemma grouped (a : Fin d → Fin (p+1) → A → ℝ) (b : Fin (p+1) → B → ℝ) :
    Factors (fun x y => ∏ k, ∑ i, a k i x * b i y) (slots d p) := by
  let P := (univ : Finset (Fin d → Fin (p+1))).image profile
  let L (s : Sym (Fin (p+1)) d) (x : A) := ∑ f with profile f = s, ∏ k, a k (f k) x
  let R (s : Sym (Fin (p+1)) d) (y : B) := (s.toMultiset.map (fun i => b i y)).prod
  refine ⟨P,inferInstance,?_,fun s => L s,fun s => R s,fun x y => ?_⟩
  · rw [Fintype.card_coe]
    refine le_min ?_ ?_
    · refine (card_le_univ P).trans ?_
      rw [Sym.card_sym_eq_choose,Fintype.card_fin,show p+1+d-1 = p+d by omega]
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  dsimp only
  rw [Fintype.prod_sum]
  change _ = ∑ s : P, (fun t => L t x * R t y) s.val
  rw [sum_coe_sort P (fun t => L t x * R t y)]
  have hm : ∀ f ∈ univ, profile f ∈ P :=
    fun f hf => mem_image_of_mem _ hf
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun s _ => ?_
  unfold L
  rw [sum_mul]
  refine sum_congr rfl fun f hf => ?_
  rw [prod_mul_distrib,← (mem_filter.mp hf).2]
  congr 1
  rw [prod_eq_multiset_prod]
  change _ = (Multiset.map (fun i => b i y) (Multiset.map f univ.val)).prod
  rw [Multiset.map_map]
  rfl

private lemma enumerate {S : Finset I} (α : I → ℝ) (hi : Function.Injective α)
    (hs : S.Nonempty) (hc : S.card ≤ d) :
    ∃ r : Fin d → ℝ, ∀ J : Finset I, (∀ k, ∀ i ∈ J, r k ≠ α i) ↔ Disjoint S J := by
  have hcard : Fintype.card S ≤ Fintype.card (Fin d) := by simpa
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have : Nonempty S := hs.to_subtype
  let w := Function.invFun e
  refine ⟨fun k => α (w k),fun J => ⟨fun h => disjoint_left.mpr ?_,?_⟩⟩
  · intro i hs hj
    let j : S := ⟨i,hs⟩
    exact h (e j) i hj (by
      dsimp only
      rw [show w (e j) = j from Function.leftInverse_invFun e.injective _])
  intro hd k i hj he
  exact disjoint_left.mp hd (w k).property (hi he ▸ hj)

section Polynomial
open Polynomial

private def rootsOf (α : I → ℝ) (J : Finset I) := ∏ i ∈ J, (X - C (α i))

private lemma evaluate_roots (α : I → ℝ) (r : Fin d → ℝ) {J : Finset I} (hj : J.card ≤ p) :
    (∏ k, ∑ i : Fin (p+1), r k ^ i.val * (rootsOf α J).coeff i.val) ≠ 0 ↔
    ∀ k, ∀ i ∈ J, r k ≠ α i := by
  have hd : (rootsOf α J).natDegree < p+1 := by
    refine Nat.lt_succ_of_le (le_trans (natDegree_prod_le _ _) ?_)
    simpa
  have he (k : Fin d) : (∑ i : Fin (p+1), r k ^ i.val * (rootsOf α J).coeff i.val) =
      ∏ i ∈ J, (r k - α i) := by
    have h := eval_eq_sum_range' hd (r k)
    rw [← Fin.sum_univ_eq_sum_range] at h
    simp_rw [mul_comm (r k ^ _),← h]
    simp [rootsOf,eval_prod]
  simp_rw [he]
  simp [prod_ne_zero_iff,sub_ne_zero]

/-- A matrix detecting disjointness for all label sets in K and all
forbidden sets of size at most p, with at most (p+d choose d) factors. -/
theorem selector [Fintype I] (K : Finset A) (L : A → Finset I)
    (hpos : ∀ a ∈ K, (L a).Nonempty) (hd : ∀ a ∈ K, (L a).card ≤ d) (p : ℕ) :
    ∃ χ : A → Finset I → ℝ, Factors χ (slots d p) ∧
      ∀ a ∈ K, ∀ J : Finset I, J.card ≤ p → (χ a J ≠ 0 ↔ Disjoint (L a) J) := by
  let α (i : I) : ℝ := ((Fintype.equivFin I i).val : ℝ)
  have hi : Function.Injective α :=
    fun i j h => (Fintype.equivFin I).injective (Fin.ext (Nat.cast_injective h))
  choose! r hr using fun a ha => enumerate α hi (hpos a ha) (hd a ha)
  refine ⟨_,grouped (fun k (i : Fin (p+1)) a => (r a k)^i.val)
    (fun i J => (rootsOf α J).coeff i.val),fun a ha J hj => ?_⟩
  exact (evaluate_roots α (r a) hj).trans (hr a ha J)

end Polynomial
end LogRank.PrivateDegree
