module

public import LogRank.ScaleAlgebra.Split

/-!
# Counting partitions weighted by block factorials
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A : Type} {p q : Blocks A} {C S : Finset A}

def pf (p : Blocks A) : ℝ := ∏ C ∈ p, (C.card.factorial : ℝ)

lemma pf_pos (p : Blocks A) : 0 < pf p := by
  exact prod_pos fun C _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

lemma factorial_pair (i j : ℕ) :
    (i.factorial : ℝ) * j.factorial ≤ (i+j).factorial := by
  exact_mod_cast (show i.factorial * j.factorial ≤ (i+j).factorial by
    rw [← Nat.add_choose_mul_factorial_mul_factorial, mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega)))

variable [DecidableEq A]

lemma pf_le (h : Packing p) : pf p ≤ (covered p).card.factorial := by
  induction p using Finset.induction_on with
  | empty => simp [pf]
  | @insert C p hc ih =>
    obtain ⟨_,hp,hd⟩ := (Packing.insert_iff hc).mp h
    rw [covered_insert,card_union_of_disjoint hd,pf,prod_insert hc]
    exact (mul_le_mul_of_nonneg_left (ih hp) (Nat.cast_nonneg C.card.factorial)).trans
      (factorial_pair _ _)

private lemma sum_reflected (n : ℕ) : ∑ k ∈ range n, (2:ℝ)^(n-(k+1)) ≤ 2^n := by
  have hh := geom_sum_mul (2:ℝ) n
  simp only [show (2:ℝ)-1 = 1 by norm_num,mul_one] at hh
  simp_rw [add_comm _ 1,← Nat.sub_sub]
  rw [sum_range_reflect (fun k => (2:ℝ)^k),hh]
  linarith

omit [DecidableEq A] in
private lemma scalar_count (S : Finset A) :
    ∑ C ∈ S.powerset with C.Nonempty, (C.card.factorial:ℝ) *
        (2^(S.card-C.card) * (S.card-C.card).factorial) ≤
      2^S.card * S.card.factorial := by
  let f (k : ℕ) : ℝ := if 0 < k then
    k.factorial * (2^(S.card-k) * (S.card-k).factorial) else 0
  rw [sum_filter]
  simp_rw [← Finset.card_pos]
  change ∑ C ∈ S.powerset, f C.card ≤ _
  rw [sum_powerset]
  simp_rw [sum_powersetCard]
  rw [sum_range_succ',show f 0 = 0 by simp [f],smul_zero,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_reflected S.card)
    (Nat.cast_nonneg S.card.factorial))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun k hk => by
    have h : k+1 ≤ S.card := mem_range.mp hk
    have hh : (S.card.choose (k+1):ℝ) * (k+1).factorial * (S.card-(k+1)).factorial =
        S.card.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    dsimp only [f]
    rw [nsmul_eq_mul,ite_eq_left (by omega),← hh]
    ring)

variable [Fintype A]

private lemma count_step (hs : S.Nonempty) :
    ∑ p ∈ parts S, pf p ≤ ∑ C ∈ S.powerset with C.Nonempty,
      (C.card.factorial:ℝ) * ∑ q ∈ parts (S \ C), pf q := by
  have hh (C : Finset A) (hc : C ∈ S.powerset.filter Finset.Nonempty) :
      ∑ p ∈ parts S with C ∈ p, pf p = (C.card.factorial:ℝ) * ∑ q ∈ parts (S \ C), pf q := by
    obtain ⟨hc,hn⟩ := mem_filter.mp hc
    have he : covered {C} ⊆ S := by rw [covered_single]; exact mem_powerset.mp hc
    have ht := sum_containing (packing_single hn) he pf
    simp only [singleton_subset_iff,covered_single] at ht
    rw [ht,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hd : Disjoint (covered {C}) (covered q) :=
      remaining_disjoint (S := S) (by simpa only [covered_single])
    rw [pf,prod_union (packing_disjoint (packing_single hn) hd),prod_singleton]
    rfl
  rw [← sum_congr rfl hh]
  simp_rw [sum_filter (fun p => _ ∈ p) pf]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  obtain ⟨i,hi⟩ := hs
  rw [← he] at hi
  obtain ⟨C,hc,_⟩ := mem_biUnion.mp hi
  have hs' : C ⊆ S := he ▸ subset_covered hc
  have hmem : C ∈ S.powerset.filter Finset.Nonempty := mem_filter.mpr
    ⟨mem_powerset.mpr hs',hp.nonempty C hc⟩
  apply le_trans _ (single_le_sum (f := fun C => if C ∈ p then pf p else 0)
    (fun _ _ => by split; exact (pf_pos p).le; exact le_rfl) hmem)
  simp [hc]

/-- Counting with a distinguished block may count the same partition
several times. This upper bound suffices and costs at most a factor
of two per slot after dividing by the factorial of the total size. -/
theorem count_parts (S : Finset A) :
    ∑ p ∈ parts S, pf p ≤ 2^S.card * S.card.factorial := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [parts_empty,pf]
    refine (count_step hs).trans (le_trans ?_ (scalar_count S))
    refine sum_le_sum fun C hc => ?_
    obtain ⟨hc,hn⟩ := mem_filter.mp hc
    have ht := ih _ (sdiff_ssubset (mem_powerset.mp hc) hn)
    rw [card_sdiff_of_subset (mem_powerset.mp hc)] at ht
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

end LogRank.ScaleAlgebra
