module

public import LogRank.TwoThirds.Descent
public import LogRank.Branch
public import LogRank.Orders
public import LogRank.Rank

/-!
# Cosets as small batches of queries
-/

@[expose] public section
noncomputable section
namespace LogRank.TwoThirds
open Real Finset
open scoped Classical

open GroupEntropy.Table

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Each extra separating query decreases the residual subgroup by
at least a factor two. Stop as soon as its kernel is exactly H. -/
theorem kernel_queries (H : AddSubgroup G) :
    ∃ B : Finset (AddChar G ℂ), ann B = H ∧ (B.card:ℝ) ≤ bits H.index := by
  let S := univ.filter fun B : Finset (AddChar G ℂ) => H ≤ ann B ∧ 2^B.card ≤ (ann B).index
  have hs : S.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,fun x _ => ?_,?_⟩⟩
    · simp
    rw [card_empty,pow_zero]
    exact AddSubgroup.index_pos
  obtain ⟨B,hB,hmax⟩ := S.exists_max_image Finset.card hs
  obtain ⟨hl,hc⟩ := (mem_filter.mp hB).2
  have he : ann B = H := by
    refine le_antisymm ?_ hl
    by_contra hn
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (ann B:Set G) ⊆ H from hn)
    have hx₀ : (x : G ⧸ H) ≠ 0 := fun e => hx' ((QuotientAddGroup.eq_zero_iff x).mp e)
    obtain ⟨ψ,hψ⟩ := not_forall.mp (mt AddChar.forall_apply_eq_zero.mp hx₀)
    let q := ψ.compAddMonoidHom (QuotientAddGroup.mk' H)
    have hq : q ∉ B := fun h => hψ (hx q h)
    have hl' : H ≤ ann (insert q B) := by
      intro y hy t ht
      rcases mem_insert.mp ht with rfl|ht
      · change ψ (y : G ⧸ H) = 1
        rw [(QuotientAddGroup.eq_zero_iff y).mpr hy,AddChar.map_zero_eq_one]
      exact hl hy t ht
    have hle : ann (insert q B) ≤ ann B := fun _ hy t ht => hy t (mem_insert_of_mem ht)
    have hm : 2 ≤ (ann (insert q B)).relIndex (ann B) := by
      have h₀ : (ann (insert q B)).relIndex (ann B) ≠ 0 := by
        unfold AddSubgroup.relIndex
        exact AddSubgroup.index_ne_zero
      have h₁ : (ann (insert q B)).relIndex (ann B) ≠ 1 :=
        fun e => hψ ((AddSubgroup.relIndex_eq_one.mp e) hx _ (mem_insert_self _ _))
      omega
    have hh : insert q B ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,hl',?_⟩
      rw [card_insert_of_notMem hq,pow_succ',← AddSubgroup.relIndex_mul_index hle]
      exact Nat.mul_le_mul hm hc
    have := hmax _ hh
    rw [card_insert_of_notMem hq] at this
    omega
  refine ⟨B,he,(le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr ?_⟩
  rw [he] at hc
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hc)

/-- Any extension of a character costs at most the extra log-index.
No compatibility of extensions along different branches is required. -/
theorem order_lift (H : AddSubgroup G) (q : AddChar G ℂ) :
    addOrderOf q ≤ H.index * addOrderOf (res H q) := by
  refine addOrderOf_le_of_nsmul_eq_zero (mul_pos AddSubgroup.index_pos (addOrderOf_pos _)) ?_
  ext x
  have hx : H.index • x ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' H (H.index • x) = 0
    rw [map_nsmul,H.index_eq_card]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
  let y : H := ⟨_,hx⟩
  have h := congrArg (fun ψ : AddChar H ℂ => ψ y) (addOrderOf_nsmul_eq_zero (res H q))
  change (addOrderOf (res H q) • res H q) y = 1 at h
  rw [AddChar.nsmul_apply,res_apply] at h
  rw [AddChar.nsmul_apply,pow_mul,← AddChar.map_nsmul_eq_pow]
  exact h

theorem bits_lift (H : AddSubgroup G) (q : AddChar G ℂ) :
    bits (addOrderOf q) ≤ bits H.index + bits (addOrderOf (res H q)) := by
  refine (bits_mono (addOrderOf_pos q) (order_lift H q)).trans_eq ?_
  have hi : 0 < (H.index:ℝ) := Nat.cast_pos.mpr AddSubgroup.index_pos
  have ho : 0 < (addOrderOf (res H q):ℝ) := Nat.cast_pos.mpr (addOrderOf_pos _)
  rw [bits,bits,bits,Nat.cast_mul,log_mul hi.ne' ho.ne',add_div]

theorem bits_query (B : Finset (AddChar G ℂ)) (q : AddChar G ℂ) (hq : q ∈ B) :
    bits (addOrderOf q) ≤ bits (ann B).index := by
  have he : res (ann B) q = 0 := by
    ext x
    exact x.property q hq
  have h := bits_lift (ann B) q
  rw [he,addOrderOf_zero] at h
  simpa only [bits,Nat.cast_one,log_one,zero_div,add_zero] using h

end LogRank.TwoThirds
