module
public import LogRank.BinaryPencil.Walsh

/-! Counting kernels forces a low-rank collision of two distinct unordered frequency pairs. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]


open Module Matrix

def zeros (A : Matrix U V F) := univ.filter fun y => A *ᵥ y = 0

lemma zeros_card (A : Matrix U V F) :
    (zeros A).card * 2^A.rank = 2^Fintype.card V := by
  let W := (toLin' A).ker
  have hc : (zeros A).card = 2^finrank F W := by
    have e : (zeros A).card = Fintype.card {y // A *ᵥ y = 0} :=
      (Fintype.card_subtype _).symm
    let h : {y // A *ᵥ y = 0} ≃ (Fin (finrank F W) → Bool) := wordSpace W
    rw [e,Fintype.card_congr h,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [hc,mul_comm,← pow_add,rank_lin]
  have hd := (toLin' A).finrank_range_add_finrank_ker
  rw [finrank_pi] at hd
  exact congrArg (2^·) hd

theorem kernel_cover (L : I → Matrix U V F) (T : Finset (V → F)) {m d : ℕ}
    (hm : Fintype.card I ≤ 2^m) (hd : 2^Fintype.card V ≤ 2^d*T.card)
    (h : ∀ y ∈ T, ∃ i, L i *ᵥ y = 0) :
    ∃ i, (L i).rank ≤ m+d := by
  by_contra! hc
  let N := 2^Fintype.card V
  have ht : T ⊆ univ.biUnion (fun i => zeros (L i)) := by
    intro y hy
    obtain ⟨i,hi⟩ := h y hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hb : T.card ≤ ∑ i, (zeros (L i)).card :=
    (card_le_card ht).trans card_biUnion_le
  have hn : 2^(m+1) * N ≤ 2^m * N := by
    calc
      _ ≤ 2^(m+1) * (2^d * T.card) := Nat.mul_le_mul_left _ hd
      _ = T.card * 2^(m+d+1) := by rw [← mul_assoc,← pow_add,show m+1+d = m+d+1 by omega,mul_comm]
      _ ≤ (∑ i, (zeros (L i)).card) * 2^(m+d+1) := Nat.mul_le_mul_right _ hb
      _ ≤ ∑ _ : I, N := by
        rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (hc i))).trans_eq
          (zeros_card (L i))
      _ = Fintype.card I * N := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  have he := Nat.le_of_mul_le_mul_right hn (show 0 < N by unfold N;positivity)
  exact (Nat.not_succ_le_self m) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he)

theorem forced_collision : ForcedCollision := by
  intro I U V _ _ _ A a T k d hk hd hs i j hij ha
  let J := {w : I × I // ¬ Same i j w.1 w.2}
  let L (w : J) := (A i + A j) - (A w.val.1 + A w.val.2)
  have hJ : Fintype.card J ≤ 2^(2*k) := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod,two_mul,pow_add]
    exact Nat.mul_le_mul hk hk
  have he (y) (hy : y ∈ T) : ∃ w, L w *ᵥ y = 0 := by
    obtain ⟨p,q,hpq,h⟩ := pair_collision (fun t => A t *ᵥ y) (a y) (hs _ hy)
      hij (ha _ hy).1 (ha _ hy).2
    refine ⟨⟨(p,q),hpq⟩,?_⟩
    simp only [L,sub_mulVec,add_mulVec,sub_eq_zero]
    exact h
  obtain ⟨w,hw⟩ := kernel_cover L T hJ hd he
  exact ⟨w.val.1,w.val.2,w.property,hw⟩

end LogRank.BinaryPencil
