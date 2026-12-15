module
public import LogRank.Fractional.Completion.Patch

/-!
# Gluing predictions to a translation matrix

After dropping rows with many incompatible partners, every two remaining
rows have equal predictions wherever both are defined. A common compatible
row witnessing that equality exists by counting.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Completion
open Finset
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {K : Type*} [Field K]
variable {T : Finset G} {f : G → K} {k : ℕ}

namespace Patch
variable (p : Patch T f k)

lemma dense (h : 36*k*Tᶜ.card ≤ Fintype.card G) :
    2 * (p.goodᶜ.card + p.Yᶜ.card) ≤ Fintype.card G := by
  have h₁ := p.few_bad
  have h₂ := p.cols
  nlinarith only [h,h₁,h₂]

lemma witness (h : 36*k*Tᶜ.card ≤ Fintype.card G) (z : G) (A B : Finset G)
    (ha : 8*A.card ≤ Fintype.card G) (hb : 8*B.card ≤ Fintype.card G) :
    ∃ w ∈ p.good, w⁻¹*z ∈ p.Y ∧ w ∉ A ∧ w ∉ B := by
  let Z := univ.filter fun w => w⁻¹*z ∉ p.Y
  have hz : Z.card ≤ p.Yᶜ.card := small_holes p.Y Z (fun w => w⁻¹*z)
    ((mul_left_injective z).comp inv_injective) (fun w hw => (mem_filter.mp hw).2)
  by_contra! hn
  have hs : univ ⊆ (p.goodᶜ ∪ Z) ∪ (A ∪ B) := by
    intro w _
    by_cases hw : w ∈ p.good
    · by_cases hy : w⁻¹*z ∈ p.Y
      · by_cases hwa : w ∈ A
        · exact mem_union_right _ (mem_union_left _ hwa)
        exact mem_union_right _ (mem_union_right _ (hn w hw hy hwa))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hy⟩))
    exact mem_union_left _ (mem_union_left _ (mem_compl.mpr hw))
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  rw [card_univ] at hc
  have hd := p.dense h
  have hn := Fintype.card_pos (α := G)
  omega

lemma compatible {x y z : G} (hx : x ∈ p.good) (hy : y ∈ p.good)
    (hxz : x⁻¹*z ∈ p.Y) (hyz : y⁻¹*z ∈ p.Y) (hn : y ∉ p.partners x) :
    p.predict x z = p.predict y z := by
  by_contra h
  exact hn (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).1,(mem_filter.mp hy).1,z,hxz,hyz,h⟩)

lemma agree (h : 36*k*Tᶜ.card ≤ Fintype.card G) {x y z : G}
    (hx : x ∈ p.good) (hy : y ∈ p.good)
    (hxz : x⁻¹*z ∈ p.Y) (hyz : y⁻¹*z ∈ p.Y) : p.predict x z = p.predict y z := by
  obtain ⟨w,hw,hwz,ha,hb⟩ := p.witness h z (p.partners x) (p.partners y)
    (mem_filter.mp hx).2 (mem_filter.mp hy).2
  exact (p.compatible hx hw hxz hwz ha).trans (p.compatible hy hw hyz hwz hb).symm

include p in
lemma glue (h : 36*k*Tᶜ.card ≤ Fintype.card G) :
    ∃ F : G → K, (∀ z ∈ T, F z = f z) ∧ (products F).rank ≤ 2*k := by
  have he (z : G) : ∃ w ∈ p.good, w⁻¹*z ∈ p.Y := by
    obtain ⟨w,hw,hwz,_⟩ := p.witness h z ∅ ∅ (by simp) (by simp)
    exact ⟨w,hw,hwz⟩
  choose w hw hwz using he
  let F (z : G) := p.predict (w z) z
  refine ⟨F,fun z hz => ?_,?_⟩
  · have he := p.agrees _ (mem_filter.mp (hw z)).1 _ (hwz z) (by simpa using hz)
    simpa only [F,predict,mul_inv_cancel_left] using he
  have hem : (products F).submatrix (fun x : p.good => x.val) (fun y : p.Y => y.val) =
      p.L.submatrix (fun x : p.good => x.val) (fun y : p.Y => y.val) := by
    ext x y
    change p.predict (w (x.val*y.val)) (x.val*y.val) = p.L x.val y.val
    rw [p.agree h (hw _) x.property (hwz _) (by simp)]
    simp [predict]
  have hr : rankOn (products F) p.good p.Y ≤ k := by
    unfold rankOn
    rw [hem]
    exact (p.L.rank_submatrix_le _ _).trans p.rank
  exact (product_rank_twice _ _ _ (p.dense h)).trans (Nat.mul_le_mul_left _ hr)

end Patch

theorem complete (hr : LocalRank T f k) (h : 36*k*Tᶜ.card ≤ Fintype.card G) :
    ∃ F : G → K, (∀ z ∈ T, F z = f z) ∧ (products F).rank ≤ 2*k := by
  obtain ⟨p⟩ := hr.patch
  exact p.glue h

end LogRank.Fractional.Completion
