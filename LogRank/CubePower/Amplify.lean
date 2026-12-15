module
public import LogRank.CubePower.Variance

/-! Averaging a signal test over copies of its auxiliary input. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n : ℕ} {Q : Mat (ι × κ)} {v : κ → ℝ}

def amplify (n : ℕ) (Q : Mat (ι × κ)) : Mat (ι × (Fin n → κ)) :=
  (n:ℝ)⁻¹ • ∑ i : Fin n, site i Q

lemma amplify_effect (hn : 0 < n) (h : Contractive Q) : Contractive (amplify n Q) := by
  have : NeZero n := ⟨hn.ne'⟩
  have ht := Contractive.of_average (μ := Law.uniform (Fin n)) (F := fun i => site i Q)
    (fun i _ => site_effect i h)
  simpa only [average,Law.uniform,Fintype.card_fin,one_div,amplify,Finset.smul_sum] using ht

lemma amplify_eq (hn : 0 < n) (hv : v ⬝ᵥ v = 1) :
    fixRight (amplify n Q) (copiesVec (Fin n) v) = fixRight Q v := by
  rw [amplify,fixRight,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  change (n:ℝ)⁻¹ • (∑ i : Fin n, fixRight (site i Q) (copiesVec (Fin n) v)) = _
  simp only [one_site_eq _ _ hv,sum_const,card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (show (n:ℝ) ≠ 0 by positivity),one_smul]

def noise (n : ℕ) (Q : Mat (ι × κ)) (f : ι → ℝ) (v : κ → ℝ) :=
  amplify n Q *ᵥ pairVec f (copiesVec (Fin n) v) -
    pairVec (fixRight Q v *ᵥ f) (copiesVec (Fin n) v)

omit [DecidableEq ι] [DecidableEq κ] in
lemma variance_bound {J : Type} [Fintype J] (a : J → ι → ℝ) {c : ℝ}
    (h : ∀ i, a i ⬝ᵥ a i ≤ c)
    (ho : ∀ i j, i ≠ j → a i ⬝ᵥ a j = 0) :
    (∑ i, a i) ⬝ᵥ (∑ i, a i) ≤ Fintype.card J * c := by
  simp only [sum_dotProduct,dotProduct_sum]
  refine le_trans ?_ (show (∑ _i : J, c) = Fintype.card J * c by simp).le
  refine sum_le_sum fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => ho j i hj)]
  exact h i

lemma noise_bound (hn : 0 < n) (h : Contractive Q) (hv : v ⬝ᵥ v = 1)
    (f : ι → ℝ) : noise n Q f v ⬝ᵥ noise n Q f v ≤ (f ⬝ᵥ f)/n := by
  have hn' : 0 < (n:ℝ) := by positivity
  let a (i : Fin n) := residual i Q f v
  have he : noise n Q f v = (n:ℝ)⁻¹ • (∑ i, a i) := by
    simp only [a,residual,noise,amplify,smul_mulVec,Matrix.sum_mulVec,sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,smul_smul,
      inv_mul_cancel₀ hn'.ne',one_smul]
  rw [he,dot_scale]
  have ht := variance_bound a (fun i => residual_norm i h f hv)
    (fun _ _ hij => residual_orth hij Q f hv)
  rw [Fintype.card_fin] at ht
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  field_simp
  exact le_rfl

end LogRank.CubePower
