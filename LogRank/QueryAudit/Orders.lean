module
public import LogRank.Queries

/-! Exact answer set and bit cost of a finite abelian character. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate


variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Only values attained somewhere in the whole group are possible answers. -/
def answers (q : AddChar G ℂ) : Finset ℂ := univ.image q

lemma mem_answers (q : AddChar G ℂ) (x : G) : q x ∈ answers q :=
  mem_image_of_mem _ (mem_univ _)

omit [Fintype G] in
lemma nonzero (q : AddChar G ℂ) (x : G) : q x ≠ 0 := by
  have ht : q x * q (-x) = 1 := by rw [← AddChar.map_add_eq_mul,add_neg_cancel]; simp
  exact left_ne_zero_of_mul_eq_one ht

lemma product_shift (q : AddChar G ℂ) (x : G) :
    (∏ z ∈ answers q, q x * z) = ∏ z ∈ answers q, z := by
  refine prod_bij (fun z _ => q x * z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    rw [← AddChar.map_add_eq_mul]
    exact mem_answers _ _
  · intro z _ w _ he
    exact mul_left_cancel₀ (nonzero q x) he
  · intro z hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact ⟨_,mem_answers q (-x+y),by rw [← AddChar.map_add_eq_mul,add_neg_cancel_left]⟩

lemma order_dvd_count (q : AddChar G ℂ) : addOrderOf q ∣ (answers q).card := by
  have hp : (∏ z ∈ answers q, z) ≠ 0 := by
    refine prod_ne_zero_iff.mpr ?_
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact nonzero q x
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  ext x : 1
  rw [AddChar.nsmul_apply,AddChar.zero_apply]
  apply mul_right_cancel₀ hp
  have he := product_shift q x
  rw [prod_mul_distrib,prod_const] at he
  rwa [one_mul]

theorem count_eq (q : AddChar G ℂ) : (answers q).card = addOrderOf q := by
  refine le_antisymm ?_ (Nat.le_of_dvd (card_pos.mpr ⟨_,mem_answers q 0⟩) (order_dvd_count q))
  let S := Polynomial.nthRoots (addOrderOf q) (1 : ℂ)
  have hs : answers q ⊆ S.toFinset := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    rw [Multiset.mem_toFinset,Polynomial.mem_nthRoots (addOrderOf_pos q)]
    rw [← AddChar.nsmul_apply,addOrderOf_nsmul_eq_zero, AddChar.zero_apply]
  exact (card_le_card hs).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

/-- A fixed-length encoding using k bits exists exactly when the
character query charge in the challenge is at most k. -/
theorem bits_iff (q : AddChar G ℂ) (k : ℕ) :
    Nat.clog 2 (addOrderOf q) ≤ k ↔ Nonempty (↥(answers q) ↪ (Fin k → Bool)) := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),← count_eq q]
  have hc : Fintype.card (Fin k → Bool) = 2^k := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [← hc,← Fintype.card_coe]
  exact ⟨Function.Embedding.nonempty_of_card_le,fun ⟨e⟩ => Fintype.card_le_of_embedding e⟩

end LogRank.QueryAudit
