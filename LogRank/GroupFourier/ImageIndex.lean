module

public import LogRank.GroupFourier.Features

/-! Exact and logarithmic indices of images under subgroup restriction. -/
@[expose] public section
noncomputable section
open scoped Classical
open Finset Real
namespace LogRank.GroupEntropy

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
namespace URep
variable (U : URep G ι) (H : Subgroup G)

lemma ker_restrict : (U.restrict H).ker = U.ker.subgroupOf H := by
  ext g
  rw [mem_ker, restrict_mat, Subgroup.mem_subgroupOf, U.mem_ker]

lemma index_restrict_dvd : (U.restrict H).ker.index ∣ U.ker.index := by
  rw [ker_restrict]
  have : U.ker.Normal := MonoidHom.normal_ker _
  exact U.ker.relIndex_dvd_index_of_normal H

variable [Fintype G]

lemma index_restrict_le : (U.restrict H).ker.index ≤ U.ker.index :=
  Nat.le_of_dvd Subgroup.index_pos (U.index_restrict_dvd H)

lemma index_restrict_iff : (U.restrict H).ker.index = U.ker.index ↔ U.Full H := by
  rw [index_ker,index_ker,Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  have h : Set.range (U.restrict H).mat ⊆ Set.range U.mat := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g,rfl⟩
  constructor
  · intro he
    have hs : Set.range U.mat ⊆ Set.range (U.restrict H).mat := by
      by_contra hn
      exact (ne_of_lt (Set.ncard_lt_ncard (show Set.range (U.restrict H).mat ⊂
        Set.range U.mat from ⟨h,hn⟩))) he
    intro g
    obtain ⟨t,ht⟩ := hs (Set.mem_range_self g)
    exact ⟨t,t.property,ht⟩
  · intro hf
    apply congrArg Set.ncard
    apply Set.Subset.antisymm h
    rintro _ ⟨g,rfl⟩
    obtain ⟨t,ht,he⟩ := hf g
    exact ⟨⟨t,ht⟩,he⟩

lemma index_restrict_half (h : ¬ U.Full H) :
    2 * (U.restrict H).ker.index ≤ U.ker.index := by
  have hl := lt_of_le_of_ne (U.index_restrict_le H) (mt (U.index_restrict_iff H).mp h)
  obtain ⟨k,hk⟩ := U.index_restrict_dvd H
  rw [hk] at hl ⊢
  have hk' : 1 < k := by
    by_contra! h
    exact hl.not_ge (mul_le_of_le_one_right (Nat.zero_le _) h)
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ hk'

end URep
namespace Table

lemma bits_mono {n m : ℕ} (hn : 0 < n) (h : n ≤ m) : bits n ≤ bits m :=
  div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr h)) (log_nonneg (by norm_num))

lemma bits_nn {n : ℕ} (hn : 0 < n) : 0 ≤ bits n :=
  div_nonneg (log_nonneg (Nat.one_le_cast.mpr hn)) (log_nonneg (by norm_num))

lemma bits_two_mul {n : ℕ} (hn : 0 < n) : bits (2*n) = 1 + bits n := by
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  rw [bits,bits,Nat.cast_mul,Nat.cast_two,log_mul (by norm_num) (by positivity),add_div,
    div_self h2.ne']

end Table
end LogRank.GroupEntropy
