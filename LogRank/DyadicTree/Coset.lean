module
public import LogRank.Branch
public import Mathlib.GroupTheory.Index

/-! A short character test for any coset of a finite abelian group. -/
@[expose] public section
noncomputable section
namespace LogRank.DyadicTree
open Finset Real
open scoped Classical


variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Characters separate a point from a subgroup by passage to the quotient. -/
theorem separate (H : AddSubgroup G) {y : G} (hy : y ∉ H) :
    ∃ q : AddChar G ℂ, (∀ x ∈ H, q x = 1) ∧ q y ≠ 1 := by
  have hn : (y : G ⧸ H) ≠ 0 := mt (QuotientAddGroup.eq_zero_iff y).mp hy
  have hx : ∃ q : AddChar (G ⧸ H) ℂ, q y ≠ 1 := by
    by_contra! h
    have he := AddChar.sum_apply_eq_ite (y : G ⧸ H)
    rw [ite_eq_right hn] at he
    simp only [h,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he
  obtain ⟨q,hq⟩ := hx
  refine ⟨q.compAddMonoidHom (QuotientAddGroup.mk' H),fun x hx => ?_,hq⟩
  change q (x : G ⧸ H) = 1
  rw [(QuotientAddGroup.eq_zero_iff x).mpr hx,AddChar.map_zero_eq_one]

theorem smaller {H K : AddSubgroup G} (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have hne : H.relIndex K ≠ 1 := mt AddSubgroup.relIndex_eq_one.mp h.not_ge
  have hpos : 0 < H.relIndex K := AddSubgroup.index_pos (H := H.addSubgroupOf K)
  have he := H.relIndex_mul_card K
  rw [inf_eq_left.mpr h.le] at he
  exact (Nat.mul_le_mul_right _ (show 2 ≤ H.relIndex K by omega)).trans_eq he

/-- Each additional test at least halves the current annihilator.
Choose the largest batch satisfying the resulting cardinality budget. -/
theorem exact_ann (H : AddSubgroup G) :
    ∃ A : Finset (AddChar G ℂ), ann A = H ∧ 2^A.card * Nat.card H ≤ Nat.card G := by
  let T := univ.filter fun A : Finset (AddChar G ℂ) =>
    H ≤ ann A ∧ 2^A.card * Nat.card (ann A) ≤ Nat.card G
  have ht : T.Nonempty := by
    have he : ann (∅ : Finset (AddChar G ℂ)) = ⊤ := by ext; simp
    exact ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [he]⟩⟩
  obtain ⟨A,hA,hm⟩ := T.exists_max_image Finset.card ht
  obtain ⟨ha,hc⟩ := (mem_filter.mp hA).2
  have hh : ann A ≤ H := by
    by_contra he
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬ (ann A : Set G) ⊆ H from he)
    obtain ⟨q,hq,hneq⟩ := separate H hy'
    have hn : q ∉ A := fun h => hneq (hy q h)
    have hs : ann (insert q A) < ann A := by
      refine lt_of_le_not_ge (fun _ hx t ht => hx t (mem_insert_of_mem ht)) ?_
      exact fun h => hneq (h hy q (mem_insert_self _ _))
    have hf : insert q A ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro x hx t ht
        rcases mem_insert.mp ht with rfl|ht
        · exact hq x hx
        exact ha hx t ht
      rw [card_insert_of_notMem hn,pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (smaller hs)).trans hc
    have := hm _ hf
    rw [card_insert_of_notMem hn] at this
    omega
  exact ⟨A,le_antisymm hh ha,(Nat.mul_le_mul_left _ (AddSubgroup.card_le_of_le ha)).trans hc⟩

/-- A constant affine copy of codimension at most B yields a constant
leaf after at most B permitted queries whenever all queries are available. -/
theorem branch {J : Type} [AddCommGroup J] [Fintype J] (ι : J →+ G) (x : G)
    (hi : Function.Injective ι) {B : ℝ} {f : G → Bool}
    (hc : log (Nat.card G:ℝ) - log (Nat.card J:ℝ) ≤ B * log 2)
    (hf : ∀ y, f (x+ι y) = f x) {Q : AddChar G ℂ → Prop} (hQ : ∀ q, Q q) :
    ConstantBranch Q f B := by
  obtain ⟨A,ha,hs⟩ := exact_ann ι.range
  have hk : Nat.card J ≤ Nat.card ι.range :=
    Nat.card_le_card_of_injective (fun y => (⟨ι y,y,rfl⟩ : ι.range))
      (fun _ _ he => hi (congrArg Subtype.val he))
  have h₁ : (2:ℝ)^A.card * Nat.card J ≤ Nat.card G := by
    exact_mod_cast (Nat.mul_le_mul_left _ hk).trans hs
  have hp : 0 < (Nat.card J:ℝ) := by exact_mod_cast Nat.card_pos (α := J)
  have h₂ := log_le_log (by positivity) h₁
  rw [log_mul (by positivity) hp.ne',log_pow] at h₂
  have ht : 0 < log 2 := log_pos (by norm_num)
  refine ⟨A,fun q _ => hQ q,le_of_mul_le_mul_right (by linarith) ht,x,?_⟩
  intro y hy
  have he := answer_eq_iff.mp hy
  rw [ha] at he
  obtain ⟨z,hz⟩ := AddMonoidHom.mem_range.mp he
  simpa only [hz,add_sub_cancel] using hf z

end LogRank.DyadicTree
