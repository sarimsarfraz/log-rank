module
public import LogRank.MatchingCover.Play
public import LogRank.MixedAnd.Catalog

/-!
# Public positive certificates

A certificate is a list of row predicates that hold at the given row.
For the particular column every row satisfying the list must have the
same output. The list can depend on both inputs. Pairing each list
with a possible output produces a monochromatic rectangle cover.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover
open Finset
open scoped Classical

variable {X Y A Z : Type} {m b R : ℕ}

variable [Fintype X] [Fintype Y]

/-- From certificates of at most m positive tests chosen among R predicates,
with outputs in the integer interval from 0 through b. -/
theorem certified (f : X → Y → Fin (b+1)) (K : Finset A) (P : A → X → Bool)
    (hk : K.card ≤ R)
    (h : ∀ x y, ∃ S ⊆ K, S.card ≤ m ∧ (∀ j ∈ S, P j x = true) ∧
      ∀ x', (∀ j ∈ S, P j x' = true) → f x' y = f x y) :
    ValueProtocol f (6*(Nat.clog 2 (2 + (R+1)^m*(b+1)))^2) := by
  let E := MixedAnd.words K (m) ×ˢ (univ : Finset (Fin (b+1)))
  let U (a : List A × Fin (b+1)) := univ.filter fun x => ∀ j ∈ a.1, P j x = true
  let V (a : List A × Fin (b+1)) := univ.filter fun y => ∀ x ∈ U a, f x y = a.2
  refine cover f E U V ?_ ?_ ?_
  · unfold E
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((MixedAnd.card_words _ _).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ hk) _))
  · intro a _ x hx y hy x' hx' y' hy'
    exact ((mem_filter.mp hy).2 x hx).trans ((mem_filter.mp hy').2 x' hx').symm
  intro x y
  obtain ⟨S,hs,hc,hp,hf⟩ := h x y
  refine ⟨(S.toList,f x y),mem_product.mpr ⟨?_,mem_univ _⟩,?_,?_⟩
  · exact MixedAnd.mem_words (fun _ hj => hs (mem_toList.mp hj)) (by simpa)
  · exact mem_filter.mpr ⟨mem_univ _,fun _ hj => hp _ (mem_toList.mp hj)⟩
  exact mem_filter.mpr ⟨mem_univ _,fun x' hx' =>
    hf x' (fun j hj => (mem_filter.mp hx').2 j (mem_toList.mpr hj))⟩

end LogRank.MatchingCover
