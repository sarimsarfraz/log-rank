module
public import LogRank.PPTEquality.Gap

/-! An exponential counting estimate for the agreements of words with a fixed word. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


abbrev symbol (t : ℕ) := Fin (2^t)

theorem symbol_positive (t : ℕ) : Nonempty (symbol t) :=
  ⟨⟨0,by positivity⟩⟩

variable {t : ℕ}

def agree (v w : I → symbol t) : ℕ := (univ.filter fun i => v i = w i).card

lemma agree_comm (v w : I → symbol t) : agree v w = agree w v := by
  simp [agree,eq_comm]

lemma agree_self (v : I → symbol t) : agree v v = Fintype.card I := by
  simp [agree]

def weight (a b : symbol t) : ℕ := if a = b then 2^t else 1

lemma weight_sum (a : symbol t) : ∑ b, weight a b ≤ 2 * 2^t := by
  calc
    _ ≤ ∑ b : symbol t, ((if a = b then 2^t else 0) + 1) := by
      exact sum_le_sum fun b _ => by unfold weight; split <;> omega
    _ = _ := by simp [sum_add_distrib,symbol,two_mul]

lemma weight_prod (v w : I → symbol t) : ∏ i, weight (v i) (w i) = 2^(t * agree v w) := by
  rw [pow_mul]
  simp only [weight,prod_ite,prod_const,agree,one_pow,mul_one]

lemma packing_sum (v : I → symbol t) :
    ∑ w : I → symbol t, 2^(t * agree v w) ≤ 2^(Fintype.card I) * Fintype.card (I → symbol t) := by
  simp only [← weight_prod]
  rw [← Fintype.prod_sum (fun i b => weight (v i) b)]
  refine (prod_le_prod fun i _ => weight_sum (v i)).trans_eq ?_
  rw [prod_const,card_univ,mul_pow,Fintype.card_fun]
  simp [symbol]

lemma packing (hX : Fintype.card X ≤ 2 ^ Fintype.card I) (S : Finset X)
    (v : X → I → symbol t) :
    ∃ w : I → symbol t, ∀ x ∈ S, t * agree (v x) w ≤ 2 * Fintype.card I := by
  have h : ∑ w : I → symbol t, ∑ x ∈ S, 2^(t * agree (v x) w) ≤
      ∑ _ : I → symbol t, 2^(2 * Fintype.card I) := by
    rw [sum_comm]
    refine (sum_le_sum fun x _ => packing_sum (v x)).trans ?_
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,
      two_mul,pow_add]
    refine (Nat.mul_le_mul_right _ ((card_le_univ S).trans hX)).trans_eq ?_
    simp only [Nat.cast_id]
    ring
  have := symbol_positive t
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty h
  refine ⟨w,fun x hx => (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp ?_⟩
  exact (single_le_sum (f := fun z => 2^(t * agree (v z) w)) (fun _ _ => by positivity) hx).trans hw

end LogRank.PPT.EqComm
