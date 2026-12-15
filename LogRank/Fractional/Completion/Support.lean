module
public import LogRank.Fractional.Completion.Pivot
public import LogRank.Fractional.Products

/-!
# Sparse support in low rank

Columns with at most e nonzero entries can occupy at most e times
the rank many rows. This will be used both for gluing and for proving
that a real-valued extension takes only sign values.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Matrix TwoThirds
open scoped Classical

variable {X Y : Type} {K : Type*} [Field K]

lemma rank_sub_bound [Fintype X] [Fintype Y] (M N : Matrix X Y K) :
    (M - N).rank ≤ M.rank + N.rank := by
  have h := ((Factors.full (fun x y => M x y)).add
    ((Factors.full (fun x y => N x y)).scale (-1))).rank_le
  have he : (M - N) = Matrix.of (fun x y => M x y + -1 * N x y) := by
    ext x y
    simp [sub_eq_add_neg]
  rw [he]
  exact h

lemma card_cover_bound {S : Finset X} {T : Finset Y} {e : ℕ} (P : X → Y → Prop) [∀ x y, Decidable (P x y)]
    (hc : ∀ x ∈ S, ∃ y ∈ T, P x y)
    (he : ∀ y ∈ T, (S.filter fun x => P x y).card ≤ e) : S.card ≤ T.card * e := by
  have hs : S ⊆ T.biUnion (fun y => S.filter fun x => P x y) := by
    intro x hx
    obtain ⟨y,hy,h⟩ := hc x hx
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,h⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum he).trans_eq (by rw [sum_const,smul_eq_mul])))

lemma nonzero_basis_column {M : Matrix X Y K} {A : Finset X} {B T : Finset Y}
    (h : Spans Mᵀ B A T) {x : X} (hx : x ∈ A) {y : Y} (hy : y ∈ B)
    (hne : M x y ≠ 0) : ∃ j ∈ T, M x j ≠ 0 := by
  by_contra! hz
  obtain ⟨c,hc⟩ := h y hy
  apply hne
  rw [show M x y = _ from hc x hx]
  exact sum_eq_zero fun j hj => by rw [transpose_apply,hz j hj,mul_zero]

lemma support_bound [Fintype Y] (M : Matrix X Y K) (A : Finset X) (B : Finset Y) {e : ℕ}
    (ha : ∀ x ∈ A, ∃ y ∈ B, M x y ≠ 0)
    (hb : ∀ y ∈ B, (A.filter fun x => M x y ≠ 0).card ≤ e) : A.card ≤ M.rank * e := by
  obtain ⟨T,ht,hs,h⟩ := basis_exists Mᵀ B A
  rw [rankOn_transpose] at hs
  have hi : T.card ≤ M.rank := hs.le.trans
    (M.rank_submatrix_le (fun x : A => x.val) (fun y : B => y.val))
  refine le_trans ?_ (Nat.mul_le_mul_right e hi)
  refine card_cover_bound (fun x y => M x y ≠ 0) ?_ (fun y hy => hb y (ht hy))
  intro x hx
  obtain ⟨y,hy,hne⟩ := ha x hx
  exact nonzero_basis_column h hx hy hne

namespace Completion

variable {G : Type} [Group G] [Fintype G]

omit [Group G] in
lemma small_holes (T : Finset G) (S : Finset X) (u : X → G)
    (hu : Function.Injective u) (h : ∀ x ∈ S, u x ∉ T) : S.card ≤ Tᶜ.card :=
  card_le_card_of_injOn u (fun x hx => mem_compl.mpr (h x hx)) hu.injOn

omit [Group G] in
lemma small_restriction (T : Finset G) (J : Finset Y) (p : G → Y → G)
    (hp : ∀ y, Function.Injective (fun x => p x y)) :
    (univ.filter fun x => ∀ y ∈ J, p x y ∈ T)ᶜ.card ≤ J.card * Tᶜ.card := by
  refine card_cover_bound (fun x y => p x y ∉ T) ?_ (fun y _ =>
    small_holes T _ (fun x => p x y) (hp y) (fun _ hx => (mem_filter.mp hx).2))
  intro x hx
  by_contra! hn
  exact mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,hn⟩)

lemma vanishing (T : Finset G) (f : G → K) (hf : ∀ x ∈ T, f x = 0)
    (hs : (products f).rank * Tᶜ.card < Fintype.card G) : ∀ x, f x = 0 := by
  intro z
  by_contra hn
  suffices h : (univ : Finset G).card ≤ (products f).rank * Tᶜ.card by
    rw [card_univ] at h
    exact hs.not_ge h
  refine support_bound _ univ univ (fun x _ => ⟨x⁻¹*z,mem_univ _,?_⟩) ?_
  · simpa [products] using hn
  intro y _
  refine small_holes T _ (fun x => x*y) (mul_left_injective y) ?_
  exact fun x hx h => (mem_filter.mp hx).2 (hf _ h)

end Completion
end LogRank.Fractional
