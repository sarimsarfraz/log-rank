module

public import LogRank.Transversal.Interactions

/-!
# A box with constant parity on opposite corners
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type} [Fintype I]

variable {u v x y : I → Fin 3}

/-- The mixed second difference is the cost of exchanging just one endpoint
of the two directed pairs. -/
lemma exchange {a b c d : Bit} : b+c = a+d + ((a+b)+(c+d)) := by
  calc
    b+c = (b+c) + ((a+a) + (d+d)) := by simp [CharTwo.add_self_eq_zero]
    _ = _ := by ac_rfl

omit [Fintype I] in
lemma opposite_edge (q : Terms I) (hne : ∀ i, u i ≠ v i)
    (h : Opposite u v x y) (i j : I) :
    q i j (x i) (x j) + q i j (y i) (y j) =
      q i j (u i) (u j) + q i j (v i) (v j) +
      ((if x i = u i then 0 else 1) + (if x j = u j then 0 else 1)) * cross q u v i j := by
  rcases h i with ⟨hi,hi'⟩|⟨hi,hi'⟩ <;> rcases h j with ⟨hj,hj'⟩|⟨hj,hj'⟩ <;>
    simp only [hi,hi',hj,hj',ite_true,ite_eq_right (hne i).symm,
      ite_eq_right (hne j).symm,add_zero,zero_add,zero_mul,one_mul,CharTwo.add_self_eq_zero]
  · exact exchange
  · rw [add_comm (q i j (v i) (u j))]
    exact exchange
  exact add_comm _ _

lemma pair_cancellation (c : I → I → Bit) (g : I → Bit)
    (h : ∀ i, ∑ j, (c i j + c j i) = 0) :
    ∑ i, ∑ j, (g i + g j) * c i j = 0 := by
  calc
    _ = ∑ i, g i * (∑ j, (c i j + c j i)) := by
      simp only [add_mul,mul_sum,mul_add,sum_add_distrib]
      congr 1
      exact sum_comm
    _ = 0 := by simp [h]

theorem box_parity : BoxParity := by
  intro I _ e he
  obtain ⟨b,p,q,h⟩ := he
  obtain ⟨u,v,hne,hbal⟩ := balanced_pairs q
  refine ⟨u,v,hne,?_⟩
  intro x y ho
  have h₁ (i : I) : p i (x i) + p i (y i) = p i (u i) + p i (v i) := by
    rcases ho i with ⟨hi,hj⟩|⟨hi,hj⟩ <;> rw [hi,hj]
    exact add_comm _ _
  let g (i : I) : Bit := if x i = u i then 0 else 1
  have hc := pair_cancellation (cross q u v) g hbal
  unfold g at hc
  rw [h x,h y,h u,h v]
  conv_lhs => rw [add_add_add_comm]
  conv_rhs => rw [add_add_add_comm]
  congr 1
  · conv_lhs => rw [add_add_add_comm,← sum_add_distrib]
    conv_rhs => rw [add_add_add_comm,← sum_add_distrib]
    simp_rw [h₁]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib,opposite_edge q hne ho]
  simp only [sum_add_distrib,hc,add_zero]

#print axioms box_parity

end LogRank.Transversal
