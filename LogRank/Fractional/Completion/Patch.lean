module
public import LogRank.Fractional.Completion.Overlap

/-!
# Consistency of the completed rectangle under translations

A row x predicts values on xY. For a fixed h, compare the predictions
of x and xh. The difference on the common domain has rank at most
twice that of the patch, and all nonzero entries lie over holes.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Completion
open Finset
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {K : Type*} [Field K]

def LocalRank (T : Finset G) (f : G → K) (k : ℕ) : Prop :=
  ∀ A B : Finset G, (∀ x ∈ A, ∀ y ∈ B, x*y ∈ T) → rankOn (products f) A B ≤ k

structure Patch (T : Finset G) (f : G → K) (k : ℕ) where
  X : Finset G
  Y : Finset G
  L : Matrix G G K
  rows : Xᶜ.card ≤ k * Tᶜ.card
  cols : Yᶜ.card ≤ k * Tᶜ.card
  rank : L.rank ≤ k
  agrees : ∀ x ∈ X, ∀ y ∈ Y, x*y ∈ T → L x y = f (x*y)

variable {T : Finset G} {f : G → K} {k : ℕ}

lemma LocalRank.patch (h : LocalRank T f k) : Nonempty (Patch T f k) := by
  obtain ⟨I,J,hp⟩ := pivot_exists (products f) (fun x y => x*y ∈ T)
  have hi : I.card ≤ k := hp.full.ge.trans (h I J hp.seen)
  obtain ⟨L,hl,he⟩ := hp.interpolate
  refine ⟨⟨univ.filter (fun x => ∀ y ∈ J, x*y ∈ T),
    univ.filter (fun y => ∀ x ∈ I, x*y ∈ T),L,?_,?_,hl.trans hi,?_⟩⟩
  · convert (small_restriction T J (fun x y => x*y) mul_left_injective).trans
      (Nat.mul_le_mul_right _ (hp.size.le.trans hi)) using 1
    congr 2
    ext; simp
  · convert (small_restriction T I (fun y x => x*y) mul_right_injective).trans
      (Nat.mul_le_mul_right _ hi) using 1
    congr 2
    ext; simp
  exact fun x hx y hy => he x y (mem_filter.mp hx).2 (mem_filter.mp hy).2

namespace Patch

variable (p : Patch T f k)

def predict (x z : G) : K := p.L x (x⁻¹*z)

def Bad (x y : G) : Prop :=
  x ∈ p.X ∧ y ∈ p.X ∧ ∃ z, x⁻¹*z ∈ p.Y ∧ y⁻¹*z ∈ p.Y ∧ p.predict x z ≠ p.predict y z

def shiftError (h : G) : Matrix G G K :=
  p.L - p.L.submatrix (fun x => x*h) (fun y => h⁻¹*y)

lemma rank_error (h : G) : (p.shiftError h).rank ≤ 2*k := by
  rw [two_mul]
  exact (rank_sub_bound _ _).trans (Nat.add_le_add p.rank
    ((p.L.rank_submatrix_le _ _).trans p.rank))

lemma error_zero (h x y : G) (hx : x ∈ p.X) (hx' : x*h ∈ p.X)
    (hy : y ∈ p.Y) (hy' : h⁻¹*y ∈ p.Y) (ht : x*y ∈ T) : p.shiftError h x y = 0 := by
  have he : x*h*(h⁻¹*y) = x*y := by simp [mul_assoc]
  change p.L x y - p.L (x*h) (h⁻¹*y) = 0
  rw [p.agrees x hx y hy ht,
    p.agrees _ hx' _ hy' (he.symm ▸ ht),he,sub_self]

lemma bad_shift (h : G) :
    (univ.filter fun x => p.Bad x (x*h)).card ≤ 2*k*Tᶜ.card := by
  let A := univ.filter fun x => p.Bad x (x*h)
  let B := univ.filter fun y => y ∈ p.Y ∧ h⁻¹*y ∈ p.Y
  refine le_trans ?_ (Nat.mul_le_mul_right _ (p.rank_error h))
  refine support_bound _ A B ?_ ?_
  · intro x hx
    obtain ⟨_,_,z,hz,hz',hne⟩ := (mem_filter.mp hx).2
    rw [mul_inv_rev,mul_assoc] at hz'
    refine ⟨x⁻¹*z,mem_filter.mpr ⟨mem_univ _,hz,hz'⟩,sub_ne_zero.mpr ?_⟩
    simpa only [predict,mul_inv_rev,mul_assoc,Matrix.submatrix_apply] using hne
  intro y hy
  obtain ⟨hy,hy'⟩ := (mem_filter.mp hy).2
  refine small_holes T _ (fun x => x*y) (mul_left_injective y) ?_
  intro x hx ht
  obtain ⟨hx,hne⟩ := mem_filter.mp hx
  obtain ⟨hx,hx',_⟩ := (mem_filter.mp hx).2
  exact hne (p.error_zero h x y hx hx' hy hy' ht)

def partners (x : G) := univ.filter fun y => p.Bad x y

lemma bad_total : ∑ x, (p.partners x).card ≤ Fintype.card G * (2*k*Tᶜ.card) := by
  have hs (x : G) : (p.partners x).card = (univ.filter fun h => p.Bad x (x*h)).card := by
    simp only [partners,card_filter]
    exact (Equiv.sum_comp (Equiv.mulLeft x) (fun y => if p.Bad x y then (1:ℕ) else 0)).symm
  simp_rw [hs]
  rw [sum_filter_swap]
  exact (sum_le_sum (fun h _ => p.bad_shift h)).trans_eq
    (by rw [sum_const,smul_eq_mul,card_univ])

def good := p.X.filter fun x => 8 * (p.partners x).card ≤ Fintype.card G

lemma few_bad : p.goodᶜ.card ≤ 17*k*Tᶜ.card := by
  let Z := univ.filter fun x => Fintype.card G < 8 * (p.partners x).card
  have hz : Z.card ≤ 16*k*Tᶜ.card := by
    refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := G))
    calc
      _ = ∑ _ ∈ Z, Fintype.card G := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ x ∈ Z, 8 * (p.partners x).card := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
      _ ≤ ∑ x, 8 * (p.partners x).card :=
        sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := by rw [← mul_sum]; exact (Nat.mul_le_mul_left 8 p.bad_total).trans_eq (by ring)
  have hi : p.goodᶜ ⊆ p.Xᶜ ∪ Z := by
    intro x hx
    by_cases hy : x ∈ p.X
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun h =>
        mem_compl.mp hx (mem_filter.mpr ⟨hy,h⟩)⟩)
    exact mem_union_left _ (mem_compl.mpr hy)
  exact (card_le_card hi).trans ((card_union_le _ _).trans
    ((Nat.add_le_add p.rows hz).trans_eq (by ring)))

end Patch
end LogRank.Fractional.Completion
