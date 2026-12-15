module

public import LogRank.TwoThirds.AbelianKernel

/-!
# Building trees by paying for all subsequent extensions
-/

@[expose] public section
noncomputable section
namespace LogRank.TwoThirds
open Real Finset
open scoped Classical

open GroupEntropy.Table

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ} {T : ℝ}

def Cosets (r : ℕ) (T : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → Bool), sparsity f ≤ r →
    ∃ a : G, ∃ H : AddSubgroup G, (∀ x, slice f H a x = f a) ∧ bits H.index ≤ T

def purse (T : ℝ) (s : ℕ) : ℝ := 8 * T * log (2 * (s:ℝ))

def Allows (r : ℕ) (T : ℝ) : Invariant :=
  fun G _ _ Q f => sparsity f ≤ r ∧ ∀ q : AddChar G ℂ,
    bits (addOrderOf q) ≤ purse T (sparsity f) → Q q

lemma purse_ge (hT : 1 ≤ T) {s : ℕ} (hs : 0 < s) : T ≤ purse T s := by
  unfold purse
  linarith only [hT,mul_le_mul_of_nonneg_left (log_size_lower hs) (zero_le_one.trans hT)]

lemma purse_gap (hT : 1 ≤ T) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (h : 8 * s ≤ 7 * t) :
    T + purse T s ≤ purse T t := by
  have he : (8:ℝ) * s ≤ 7 * t := by exact_mod_cast h
  have hh : 2 * (s:ℝ) / (2 * t) ≤ 7/8 :=
    (div_le_iff₀ (by positivity : 0 < (2:ℝ)*t)).mpr (by linarith only [he])
  have hg : 1/8 ≤ log (2 * (t:ℝ)) - log (2 * (s:ℝ)) :=
    le_trans (show 1/8 ≤ 1 - 2 * (s:ℝ) / (2 * t) by linarith only [hh])
      (log_gap (by positivity) (by positivity))
  unfold purse
  linarith only [mul_le_mul_of_nonneg_left hg (zero_le_one.trans hT)]

theorem round_of_cosets (hT : 1 ≤ T) (h : Cosets r T) : OneRound (Allows r T) T := by
  intro G _ _ Q f hf
  obtain ⟨hr,hq⟩ := hf
  have hp := sparsity_pos f
  by_cases hsmall : sparsity f ≤ 1
  · left
    have he : sparsity f = 1 := by omega
    refine ⟨_,Queries.all_support ?_,by rw [he,Nat.cast_one]; exact hT⟩
    intro q hm
    apply hq
    have ho := support_order f q hm
    rw [he,one_pow,mul_one] at ho
    refine (bits_mono (addOrderOf_pos _) ho).trans ?_
    have hz : bits 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'
    rw [hz]
    exact hT.trans (purse_ge hT hp)
  right
  obtain ⟨a,H,ha,hc⟩ := h G f hr
  obtain ⟨B,rfl,hB⟩ := kernel_queries H
  refine ⟨B,fun q hm => hq q ((bits_query B q hm).trans (hc.trans (purse_ge hT hp))),
    hB.trans hc,?_⟩
  intro b
  have hu := count_restrictions_of_constant (f := f) (ann B) a ha
  have hs : sparsity (slice f (ann B) b) ≤ ((support f).image (res (ann B))).card :=
    card_le_card (support_slice _ _ _)
  have hd : 8 * sparsity (slice f (ann B) b) ≤ 7 * sparsity f := by omega
  refine ⟨hd,(sparsity_slice_le _ _ _).trans hr,?_⟩
  intro t ht
  obtain ⟨q,rfl⟩ := res_surjective _ t
  refine ⟨q,hq q ?_,rfl⟩
  exact (bits_lift _ q).trans ((add_le_add hc ht).trans
    (purse_gap hT (sparsity_pos _) hp hd))

theorem tree_of_cosets (hT : 1 ≤ T) (h : Cosets r T) (f : G → Bool)
    (hf : sparsity f ≤ r) :
    ∃ k, CharacterTree f k ∧ (k:ℝ) ≤ purse T (sparsity f) * (purse T (sparsity f) + 1) := by
  let Q (q : AddChar G ℂ) := bits (addOrderOf q) ≤ purse T (sparsity f)
  have ha : Allows r T G Q f := ⟨hf,fun _ h => h⟩
  obtain ⟨n,hn,hb⟩ := rounds (zero_le_one.trans hT) (round_of_cosets hT h) ha
  have hb' : (n:ℝ) ≤ purse T (sparsity f) := hb
  let b := purse T (sparsity f) + 1
  have hb₀ : 0 ≤ purse T (sparsity f) := (Nat.cast_nonneg _).trans hb'
  refine ⟨_,hn.toCharacterTree (b := ⌊b⌋₊) ?_,?_⟩
  · intro q hq
    exact Nat.le_floor ((GroupBranch.ceil_bits (addOrderOf_pos q)).trans (add_le_add hq le_rfl))
  rw [Nat.cast_mul]
  exact mul_le_mul hb' (Nat.floor_le (show 0 ≤ b by unfold b; positivity))
    (Nat.cast_nonneg _) hb₀

end LogRank.TwoThirds
