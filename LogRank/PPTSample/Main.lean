module
public import LogRank.PPTSample.Uniform
public import LogRank.PPTSample.Ratio

/-!
# Sampling independently chosen copies without collisions
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Sample
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X : Type} {R S : X → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)] [∀ j, Fintype (S j)]

lemma count (R S : X → Type) [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (S j)] :
    (Fintype.card (Picks R S × Bits R):ℝ) / Fintype.card (Picks R (Twins S)) =
      ∏ j, ratio (Fintype.card (S j)) (Fintype.card (R j)) := by
  simp only [Picks,Bits,Twins,Fintype.card_prod,Fintype.card_pi,Fintype.card_embedding_eq,
    Fintype.card_sum,Fintype.card_bool,prod_const,card_univ,← two_mul,ratio,Nat.cast_mul,
    Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat,Finset.prod_div_distrib,prod_mul_distrib]

theorem compare [∀ j, Nonempty (S j)] (e : Picks R S)
    (F : Picks R (Twins S) → ℝ) (h : ∀ z, |F z| ≤ 1) :
    |(draws (tag e (fun _ _ => false))).E F -
      (draws e).E (fun a => (equiprobable (Bits R)).E (fun b => F (tag a b)))| ≤
      ∑ j, (Fintype.card (R j):ℝ)^2 / (Fintype.card (S j):ℝ) := by
  let : Nonempty (Picks R S) := ⟨e⟩
  let : Nonempty (Picks R (Twins S)) := ⟨tag e (fun _ _ => false)⟩
  have he := restriction (fun p : Picks R S × Bits R => tag p.1 p.2) tag_injective F h
  rw [count] at he
  have hr (j : X) := ratio_bound (Fintype.card_pos (α:=S j))
    (Fintype.card_le_of_embedding (e j))
  have hh := product_bound univ
    (fun j => ratio (Fintype.card (S j)) (Fintype.card (R j)))
    (fun _ => ratio_nonneg _ _) (fun j => (hr j).1)
  unfold draws
  rw [uniform_prod (fun a b => F (tag a b))]
  exact he.trans (hh.trans (sum_le_sum (fun j _ => (hr j).2)))

end LogRank.PPT.Sample
