module

public import LogRank.ScaleAlgebra.Errors

/-!
# The homogeneous symmetric square lower bound
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W V : Type} [Fintype W] [Fintype V] {a b : ℕ}

lemma tensorSquare_scale (F : Matrix (Fin a → W) (Fin b → V) ℝ) (z : ℝ) :
    tensorSquare (z • F) = z^2 • tensorSquare F := by
  rw [tensorSquare,smul_kronecker,kronecker_smul,smul_smul,← sq,Matrix.mul_smul,
    Matrix.smul_mul,tensorSquare]

lemma tensorSquare_scalar {F : Matrix (Fin 0 → W) (Fin 0 → V) ℝ} (hf : BiSymmetric F) :
    nuclear F ^ 2 ≤ nuclear (tensorSquare F) := by
  obtain ⟨G,hg,he⟩ := ScaleNuclear.polar F
  have hs : Small (dualSquare G) := by
    simpa only [one_pow,one_smul] using
      (dualSquare_small (G := G) (r := 1) (by rwa [one_smul]))
  have ht (σ τ : Equiv.Perm (Fin 0 ⊕ Fin 0)) : term F G σ τ = ip F G ^ 2 := by
    rw [Subsingleton.elim σ (parallel (1,1)),Subsingleton.elim τ (parallel (1,1)),
      term_parallel hf]
  have h := (le_abs_self _).trans (ScaleNuclear.dual (tensorSquare F) hs)
  rw [dualSquare_average] at h
  simpa only [ht,he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_sum,
    Fintype.card_fin,Nat.zero_add,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul] using h

variable {D : Family (Fin a) W} {E : Family (Fin b) V}
  {G F : Matrix (Fin a → W) (Fin b → V) ℝ}

/-- The normalized certificate, before restoring the original scale. -/
lemma normalized_square (hn : 0 < a+b) (d : Qualified D) (e : Qualified E)
    (hg : BiSymmetric G) (hb : TestBound (a+b) D E G)
    (he : energy G (whole (a+b) D) (whole (a+b) E) = 1) :
    gain (a+b) a b ^ 2 * ((2:ℝ)^(2*(a+b)+1))⁻¹ ≤
      nuclear (tensorSquare (act (whole (a+b) D) (whole (a+b) E) G)) := by
  have hs := hb.small
  rw [Fintype.card_fin,Fintype.card_fin] at hs
  exact nuclear_of_test
    (hg.action (d.natural.whole_invariant _) (e.natural.whole_invariant _)) hg
    (by rw [ip_comm]; exact he) (tolerance_sq hn)
    (across_trace hn (by simp) (by simp) d e hb he) hs

lemma rescaled_square (hn : 0 < a+b) (d : Qualified D) (e : Qualified E)
    (hg : BiSymmetric G) (hb : TestBound (a+b) D E G)
    (he : energy G (whole (a+b) D) (whole (a+b) E) = 1) (z : ℝ)
    (hr : F = z • act (whole (a+b) D) (whole (a+b) E) G) :
    ((2:ℝ)^(40*(a+b)^2))⁻¹ * nuclear F ^ 2 ≤ nuclear (tensorSquare F) := by
  have hnuc := nuclear_weighted (whole_pd _ d.adm).posSemidef
    (whole_pd _ e.adm).posSemidef he z
  have hx := whole_bound (a+b) d.adm
  have hy := whole_bound (a+b) e.adm
  rw [Fintype.card_fin] at hx hy
  have hu := mul_le_mul hx hy (fnorm_nn _) (budget_pos _).le
  rw [hr,tensorSquare_scale]
  refine (mul_le_mul_of_nonneg_left
    (hnuc.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left
    ((constant_bound (a := a) (b := b) rfl hn).trans (normalized_square hn d e hg hb he))
    (sq_nonneg _)).trans (nuclear_scale_lb _ _)

/-- A real matrix fixed by independent permutations of its two sets of
slots has a large nuclear norm after squaring and symmetrizing again.
The two sets of letters and the numbers of slots can differ. -/
theorem nuclear_tensorSquare (hf : BiSymmetric F) :
    ((2:ℝ)^(40*(a+b)^2))⁻¹ * nuclear F ^ 2 ≤ nuclear (tensorSquare F) := by
  by_cases hz : a + b = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
    simpa using tensorSquare_scalar hf
  by_cases hne : F = 0
  · obtain ⟨Y,_,hh⟩ := ScaleNuclear.polar F
    have ht : nuclear F = 0 := hh.symm.trans (hne ▸ ip_zero Y)
    rw [ht,zero_pow (by decide),mul_zero]
    exact ScaleNuclear.nonneg _
  have : Nonempty (Fin a → W) := by
    by_contra! h
    exact hne (Matrix.ext fun i _ => isEmptyElim i)
  have : Nonempty (Fin b → V) := by
    by_contra! h
    exact hne (Matrix.ext fun _ j => isEmptyElim j)
  obtain ⟨D,E,d,e,hb⟩ := choose_weights (n := a+b) (by simp) hf hne
  have hd := whole_pd (a+b) d.adm
  have he := whole_pd (a+b) e.adm
  exact rescaled_square (Nat.pos_of_ne_zero hz) d e
    (witness_symmetry hf (d.natural.whole_invariant _) (e.natural.whole_invariant _)) hb
    (witness_norm hd he hne) _ (witness_recover hd he hne)

#print axioms nuclear_tensorSquare

end LogRank.ScaleAlgebra
