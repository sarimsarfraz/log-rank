module

public import LogRank.ScaleFock.Independent
public import LogRank.ScaleAlgebra.Wick

/-!
# Words for monomials and their multi-indices
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {A W : Type} [Fintype A] {a b : ℕ}

/-- Multiplicity of every letter in a word. -/
def counts (x : A → W) : W →₀ ℕ := ∑ i, Finsupp.single (x i) 1

lemma counts_comp (x : A → W) (σ : Equiv.Perm A) : counts (x ∘ σ) = counts x :=
  Equiv.sum_comp σ (fun i => Finsupp.single (x i) 1)

lemma counts_apply (x : A → W) (w : W) :
    counts x w = Fintype.card {i // x i = w} := by
  simp only [counts,Finsupp.finsetSum_apply,Finsupp.single_apply,
    Fintype.card_subtype,Finset.card_filter]

lemma counts_append (x : Fin a → W) (y : Fin b → W) :
    counts (Fin.append x y) = counts x + counts y := by
  simp only [counts,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

variable [Fintype W]

lemma sum_counts (x : A → W) : (∑ w, counts x w) = Fintype.card A := by
  simpa only [Fintype.card_sigma,counts_apply] using Fintype.card_congr (Equiv.sigmaFiberEquiv x)

lemma length_eq_of_counts {x : Fin a → W} {y : Fin b → W} (h : counts x = counts y) :
    a = b := by
  have he := sum_counts x
  rwa [h,sum_counts,Fintype.card_fin,Fintype.card_fin,eq_comm] at he

lemma counts_fst (e : W →₀ ℕ) : counts (Sigma.fst : (Σ w, Fin (e w)) → W) = e := by
  rw [counts,Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [← Finsupp.sum_fintype e Finsupp.single (fun i => Finsupp.single_zero i)]
  exact e.sum_single

/-- Every exponent vector admits an ordering of its occurrences,
including the unique empty word in degree zero. -/
lemma exists_word (e : W →₀ ℕ) :
    ∃ x : Fin (e.sum fun _ k => k) → W, counts x = e := by
  have h : Fintype.card (Σ w, Fin (e w)) = e.sum fun _ k => k := by
    rw [Fintype.card_sigma,e.sum_fintype _ (by simp)]
    simp
  let σ := (Fintype.equivFinOfCardEq h).symm
  refine ⟨fun i => (σ i).1,?_⟩
  exact (σ.sum_comp (fun z => Finsupp.single z.1 1)).trans (counts_fst e)

end LogRank.ScaleFock
