module

public import LogRank.Inventory.Balance.Bound

/-!
# Monomials of arbitrary multiplicities

For a finite family of monomials of degree at most d, retain just
the variables appearing in that family and reduce multiplicities
modulo 2 d + 1. This is injective on all monomials of the square.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance

variable {I V Γ : Type} [AddCommMonoid I] [DecidableEq I]

def sums (S : Finset I) := (S ×ˢ S).image fun e => e.1 + e.2

def productNorm (S : Finset I) (a : I → ℂ) : ℝ :=
  ∑ z ∈ sums S, ‖∑ e ∈ S ×ˢ S with e.1 + e.2 = z, a e.1 * a e.2‖

section Key

variable [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] (S : Finset I)
  (K : I →+ Γ) (a : I → ℂ)

omit [DecidableEq I] [AddCommMonoid I] in
lemma attach_squareNorm (k : I → Γ) :
    squareNorm S.attach (fun i : S => k i) (fun i : S => a i) = squareNorm S k a := by
  refine sum_congr rfl fun z _ => congrArg norm ?_
  rw [sum_filter, sum_filter, sum_product, sum_product]
  let F := fun i j => if k i + k j = z then a i * a j else 0
  have he (i : I) := sum_attach S (F i)
  exact (sum_congr rfl fun (i : S) _ => he i).trans (sum_attach S (fun i => ∑ j ∈ S, F i j))

lemma squareNorm_exact (hk : Set.InjOn K (sums S)) :
    squareNorm S K a = productNorm S a := by
  have hsum {e : I × I} (he : e ∈ S ×ˢ S) : e.1 + e.2 ∈ sums S :=
    mem_image.mpr ⟨e, he, rfl⟩
  have hzero (z : Γ) (_ : z ∈ univ) (hz : z ∉ (sums S).image K) :
      ‖∑ e ∈ S ×ˢ S with K e.1 + K e.2 = z, a e.1 * a e.2‖ = 0 := by
    rw [sum_eq_zero, norm_zero]
    intro e he
    obtain ⟨he, h⟩ := mem_filter.mp he
    exact (hz (mem_image.mpr ⟨_, hsum he, (map_add K _ _).trans h⟩)).elim
  rw [squareNorm, ← sum_subset (subset_univ _) hzero, sum_image hk]
  refine sum_congr rfl fun z hz => congrArg norm (sum_congr ?_ fun _ _ => rfl)
  ext e
  rw [mem_filter, mem_filter, ← map_add]
  exact and_congr_right fun he => ⟨fun h => hk (hsum he) hz h, congrArg K⟩

end Key

variable [DecidableEq V]

def encode (V : Type) [DecidableEq V] (d : ℕ) (U : Finset V) :
    Multiset V →+ (↥U → ZMod (2*d+1)) where
  toFun x v := Multiset.count (v : V) x
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

omit [DecidableEq I] in
lemma finite_key (E : I →+ Multiset V) (hE : Function.Injective E)
    (R : Finset I) (d : ℕ) (hR : ∀ i ∈ R, (E i).card ≤ 2*d) :
    ∃ U : Finset V, Set.InjOn ((encode V d U).comp E) R := by
  let U := R.biUnion fun x => (E x).toFinset
  refine ⟨U, ?_⟩
  intro i hi j hj he
  apply hE
  refine Multiset.ext.mpr fun v => ?_
  by_cases hv : v ∈ U
  · have he' := congrArg ZMod.val (congrFun he ⟨v, hv⟩)
    change ((Multiset.count v (E i) : ZMod (2*d+1))).val =
      ((Multiset.count v (E j) : ZMod (2*d+1))).val at he'
    rwa [ZMod.val_natCast_of_lt (Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans (hR i hi))),
      ZMod.val_natCast_of_lt (Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans (hR j hj)))] at he'
  have hz (a) (ha : a ∈ R) : Multiset.count v (E a) = 0 :=
    Multiset.count_eq_zero.mpr fun h => hv (mem_biUnion.mpr ⟨a, ha, Multiset.mem_toFinset.mpr h⟩)
  exact (hz i hi).trans (hz j hj).symm

theorem monomial_bound (d : ℕ) (hd : 1 ≤ d) (S : Finset I)
    (E : I →+ Multiset V) (hE : Function.Injective E) (a : I → ℂ)
    (hs : ∀ i ∈ S, (E i).card ≤ d) :
    (∑ i ∈ S, ‖a i‖) ^ 2 ≤ (2 : ℝ) ^ (40*d^2) * productNorm S a := by
  have hr (i) (hi : i ∈ S ∪ sums S) : (E i).card ≤ 2*d := by
    rcases mem_union.mp hi with h|h
    · exact (hs i h).trans (by omega)
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    rw [map_add, Multiset.card_add, two_mul]
    exact add_le_add (hs _ h₁) (hs _ h₂)
  obtain ⟨U, hU⟩ := finite_key E hE _ d hr
  let K := (encode V d U).comp E
  have hk : Set.InjOn K (sums S) := hU.mono (show sums S ⊆ S ∪ sums S from subset_union_right)
  have hi : Function.Injective (fun i : S => K i) := fun i j h =>
    Subtype.ext (hU (mem_union_left _ i.2) (mem_union_left _ j.2) h)
  have hp (i : S × S) : i.1.val + i.2.val ∈ sums S :=
    mem_image.mpr ⟨(i.1.val, i.2.val), mem_product.mpr ⟨i.1.2, i.2.2⟩, rfl⟩
  rw [← squareNorm_exact S K a hk, ← attach_squareNorm S a, ← sum_attach S (fun i => ‖a i‖)]
  refine coefficient_bound d hd S.attach (fun i : S => E i) _ _
    (fun _ _ h => Subtype.ext (hE h)) hi (fun i _ => hs i i.2) ?_
  intro i _ j _ h
  rw [← map_add, ← map_add] at h ⊢
  exact congrArg E (hk (hp i) (hp j) h)

end LogRank.Balance
