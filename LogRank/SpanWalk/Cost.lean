module
public import LogRank.SpanWalk.Main
public import LogRank.Ordered.Equivalence

/-! Polynomial estimates and the bounded-length corollary. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}

variable [AddCommGroup E] [Module ℝ E] {s : ℕ → X → Y → E}


lemma span_card [Fintype I] {V : Type} [AddCommGroup V] [Module ℝ V] (g : I → V) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range g)) ≤ Fintype.card I := by
  obtain ⟨J,u,hu,he,hi⟩ := exists_linearIndependent' ℝ g
  let : Fintype J := Fintype.ofInjective u hu
  rw [← he]
  exact (linearIndependent_iff_card_eq_finrank_span.mp hi).symm.le.trans
    (Fintype.card_le_of_injective u hu)

lemma width_le_length (s : ℕ → X → Y → E) (m : ℕ) : width s m ≤ m := by
  unfold width
  exact (span_card _).trans (Fintype.card_fin _).le

lemma Narrow.mono (h : Narrow s m q) (hq : q ≤ n) : Narrow s m n :=
  fun L => (h L).trans hq

def constant (k : ℕ) :=
  let K := max 2 k
  2^40*K^6*(1024*K)^(K-2)*K^(K+1)

lemma budget_le (q c k : ℕ) :
    budget q c k ≤ constant k * (Nat.clog 2 (2+q)+c)^(max 2 k + 1) := by
  let K := max 2 k
  let d := size q c
  have hd : 1 ≤ d := size_pos q c
  have hK : 2 ≤ K := le_max_left _ _
  have hm : max K d ≤ K*d :=
    max_le (Nat.le_mul_of_pos_right _ hd) (Nat.le_mul_of_pos_left _ (by omega))
  change 2^40*K^6*(max K d)^3*(1024*K*(max K d))^(K-2) ≤
    2^40*K^6*(1024*K)^(K-2)*K^(K+1)*d^(K+1)
  have heq (u : ℕ) :
      2^40*K^6*u^3*(1024*K*u)^(K-2) = 2^40*K^6*(1024*K)^(K-2)*u^(K+1) := by
    rw [mul_pow (1024*K) u,show K+1 = 3+(K-2) by omega,pow_add]
    ring
  rw [heq, mul_assoc (2^40*K^6*(1024*K)^(K-2)), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)

variable [Fintype X] [Fintype Y]

theorem polynomial_cost (hs : VectorSteps s m c) (hn : Narrow s m q)
    (h₀ : ∀ x y, s 0 x y = 0) (hh : VectorHeights s m k) :
    BobProtocol (s m) (constant k * (Nat.clog 2 (2+q)+c)^(max 2 k + 1)) :=
  (explicit hs hn h₀ hh).mono (budget_le _ _ _)

theorem length_cost (hs : VectorSteps s m c)
    (h₀ : ∀ x y, s 0 x y = 0) (hh : VectorHeights s m k) :
    BobProtocol (s m) (constant k * (Nat.clog 2 (2+m)+c)^(max 2 k + 1)) :=
  polynomial_cost hs ((narrow s m).mono (width_le_length s m)) h₀ hh

end LogRank.SpanWalk
