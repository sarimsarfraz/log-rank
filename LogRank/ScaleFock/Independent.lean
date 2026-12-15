module

public import LogRank.ScaleFock.Adjoint

/-!
# Independent variables preserve the polynomial inner product
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W U : Type} [Fintype W] [Fintype U]

lemma factorial_inl (e : W →₀ ℕ) :
    factorial (Finsupp.mapDomain (Sum.inl : W → W ⊕ U) e) = factorial e := by
  have hr (u : U) : Finsupp.mapDomain (Sum.inl : W → W ⊕ U) e (.inr u) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [factorial,Fintype.prod_sum_type]
  simp only [hr,Finsupp.mapDomain_apply_of_injective Sum.inl_injective,Nat.factorial_zero,
    prod_const_one,mul_one,factorial]

lemma inner_rename_inl (p q : MvPolynomial W ℝ) :
    inner (rename (Sum.inl : W → W ⊕ U) p) (rename Sum.inl q) = inner p q := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [rename_monomial,inner_monomial,coeff_rename_mapDomain _ Sum.inl_injective,
      factorial_inl,inner_monomial]
  | add p q hp hq =>
    rw [map_add,inner_add_left,hp,hq,inner_add_left]

lemma direction_rename_inl (f : W → ℝ) (g : U → ℝ) (p : MvPolynomial W ℝ) :
    direction (Sum.elim f g) (rename Sum.inl p) =
      rename Sum.inl (direction f p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add,direction_add,hp,hq,direction_add,map_add]
  | mul_X p w hp =>
    rw [map_mul,rename_X,direction_mul,hp,direction_X,direction_mul,direction_X,
      map_add,map_mul,map_mul,rename_C,rename_X]
    rfl

lemma direction_inr_rename_inl (f : U → ℝ) (p : MvPolynomial W ℝ) :
    direction (Sum.elim (fun _ : W => 0) f) (rename Sum.inl p) = 0 := by
  rw [direction_rename_inl]
  simp [direction]

#print axioms inner_rename_inl
#print axioms direction_inr_rename_inl

end LogRank.ScaleFock
