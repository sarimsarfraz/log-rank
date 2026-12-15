module
public import LogRank.BinaryPencil.Messages
public import LogRank.BinaryPencil.Matrix

/-! Two-sided output has a sharp extra cost of two bits per coordinate even at pointwise rank two. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise


open Matrix

lemma leaves {X Y Z : Type} {f : X → Y → Z} {n : ℕ} (h : ValueProtocol f n)
    (g : X → Y → Z) (hg : ∀ x, Function.Injective (g x))
    (hk : ∀ y, Function.Injective (fun x => g x y)) (S : Finset X) (T : Finset Y)
    (he : ∀ x ∈ S, ∀ y ∈ T, f x y = g x y) :
    S.card * T.card ≤ 2^n := by
  induction h generalizing S T with
  | leaf c n =>
    rcases S.eq_empty_or_nonempty with hS|⟨x,hx⟩
    · simp [hS]
    rcases T.eq_empty_or_nonempty with hT|⟨y,hy⟩
    · simp [hT]
    have hs : S.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      hk y ((he _ ha _ hy).symm.trans (he _ hb _ hy))
    have ht : T.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      hg x ((he _ hx _ ha).symm.trans (he _ hx _ hb))
    exact (Nat.mul_le_mul hs ht).trans (Nat.one_le_pow _ _ (by decide))
  | alice q J n _ ih =>
    have hq (b : Bool) := ih b (S.filter fun x => q x = b) T
      (fun x hx y hy => by rw [← (mem_filter.mp hx).2];exact he _ (mem_filter.mp hx).1 _ hy)
    have hs := card_filter_add_card_filter_not (s := S) (fun x => q x = true)
    simp only [Bool.not_eq_true] at hs
    rw [← hs,add_mul,pow_succ,mul_two]
    exact Nat.add_le_add (hq true) (hq false)
  | bob q J n _ ih =>
    have hq (b : Bool) := ih b S (T.filter fun y => q y = b)
      (fun x hx y hy => by rw [← (mem_filter.mp hy).2];exact he _ hx _ (mem_filter.mp hy).1)
    have ht := card_filter_add_card_filter_not (s := T) (fun y => q y = true)
    simp only [Bool.not_eq_true] at ht
    rw [← ht,mul_add,pow_succ,mul_two]
    exact Nat.add_le_add (hq true) (hq false)

variable {k : ℕ}

lemma vector_difference {n : ℕ}
    (h : ValueProtocol (fun x y : Fin k → F => y-x) n) : 2*k ≤ n := by
  have he := leaves h (fun x y => y-x) (fun _ _ _ he => sub_left_inj.mp he)
    (fun _ _ _ he => sub_right_inj.mp he) univ univ (fun _ _ _ _ => rfl)
  simp only [card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_add,← two_mul] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

def vec (i : Option (Fin k)) : Option (Fin k) → F := Pi.single i 1

def border (i : Fin k) : Matrix (Option (Fin k)) (Option (Fin k)) F :=
  vecMulVec (vec none) (vec (some i)) - vecMulVec (vec (some i)) (vec none)

theorem border_rank (z : Fin k → F) : (pencil border z).rank ≤ 2 := by
  let v := ∑ i, z i • vec (some i)
  have he : pencil border z = vecMulVec (vec none) v - vecMulVec v (vec none) := by
    ext x y
    simp only [pencil,Matrix.sum_apply,Matrix.smul_apply,border,Matrix.sub_apply,vecMulVec_apply,v,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  exact (rank_sub _ _).trans (Nat.add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _))

def appendOne (x : Fin k → F) : Option (Fin k) → F
  | none => 1
  | some i => x i

lemma border_forms (x y : Fin k → F) :
    forms border (appendOne x) (appendOne y) = y-x := by
  ext i
  simp only [forms,border,vec,sub_mulVec,vecMulVec_mulVec,dotProduct_sub,dotProduct_smul,
    dotProduct_single,single_dotProduct,appendOne,op_smul_eq_mul,one_mul,mul_one,Pi.sub_apply]

theorem readout_lower : ReadoutLower := by
  intro k
  refine ⟨border,border_rank,fun n h => vector_difference ?_⟩
  simpa only [border_forms] using h.precomp appendOne appendOne

theorem readout_counterexample (k : ℕ) (hk : 9 ≤ k) :
    ∃ A : Fin k → Matrix (Option (Fin k)) (Option (Fin k)) F,
      (∀ z, (pencil A z).rank ≤ 2) ∧ ¬ValueProtocol (forms A) (4*2+k) := by
  obtain ⟨A,h,h'⟩ := readout_lower k
  exact ⟨A,h,fun ht => by have he := h' _ ht;omega⟩

end LogRank.BinaryPencil
