module

public import LogRank.ScaleFock.Atoms

/-!
# Representing bounded-degree polynomials by symmetric arrays
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {W : Type} [Fintype W] {n : ℕ}

/-- A certificate expressing a polynomial as a finite sum of monomials
and the array as the same sum of symmetrized words. No choice of order
of the occurrences of a letter is imposed. -/
inductive Represents (n : ℕ) : MvPolynomial W ℝ → (Graded W n → ℝ) → Prop
  | zero : Represents n 0 0
  | word (d : Fin (n+1)) (x : Fin d.val → W) (r : ℝ) :
      Represents n (monomial (counts x) r) (r • wordVec d x)
  | add {p q : MvPolynomial W ℝ} {v z : Graded W n → ℝ} :
      Represents n p v → Represents n q z → Represents n (p + q) (v + z)

namespace Represents

variable {p : MvPolynomial W ℝ} {v : Graded W n → ℝ}

lemma invariant (h : Represents n p v) (e : Fin (n+1))
    (z : Fin e.val → W) (σ : Equiv.Perm (Fin e.val)) : v ⟨e,z ∘ σ⟩ = v ⟨e,z⟩ := by
  induction h with
  | zero => rfl
  | word d x r => rw [Pi.smul_apply,Pi.smul_apply,word_invariant]
  | add _ _ ih jh => rw [Pi.add_apply,Pi.add_apply,ih,jh]

lemma term (e : W →₀ ℕ) (r : ℝ) (hd : (e.sum fun _ k => k) ≤ n) :
    ∃ v, Represents n (monomial e r) v := by
  let d : Fin (n+1) := ⟨_,Nat.lt_succ_of_le hd⟩
  obtain ⟨x,hx⟩ := exists_word e
  exact ⟨_,hx ▸ word d x r⟩

lemma sum {I : Type} (s : Finset I) (p : I → MvPolynomial W ℝ)
    (hp : ∀ i ∈ s, ∃ v, Represents n (p i) v) :
    ∃ v, Represents n (∑ i ∈ s, p i) v := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0,zero⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv⟩ := hp i (mem_insert_self _ _)
    obtain ⟨z,hz⟩ := ih (fun j hj => hp j (mem_insert_of_mem hj))
    rw [sum_insert hi]
    exact ⟨v+z,hv.add hz⟩

lemma exists_of_degree (p : MvPolynomial W ℝ) (hp : p.totalDegree ≤ n) :
    ∃ v, Represents n p v := by
  have he := sum p.support (fun e => monomial e (p.coeff e))
    (fun e h => term e (p.coeff e) ((le_totalDegree h).trans hp))
  rwa [← p.as_sum] at he

end Represents
end LogRank.ScaleFock
