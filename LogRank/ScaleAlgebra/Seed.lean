module

public import LogRank.ScaleAlgebra.Orbit

/-!
# A trace-controlled extension of a positive test on a subset of slots
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I A W : Type}

/-- The normalized identity on a nonempty coordinate space. -/
def flat (I : Type) [Fintype I] [DecidableEq I] : Mat I := (Fintype.card I:ℝ)⁻¹ • (1 : Mat I)

lemma flat_pd [Fintype I] [DecidableEq I] [Nonempty I] : (flat I).PosDef :=
  PosDef.one.smul (by positivity)

lemma flat_trace [Fintype I] [DecidableEq I] [Nonempty I] : (flat I).trace = 1 := by
  rw [flat,trace_smul,trace_one,smul_eq_mul,inv_mul_cancel₀ (by positivity)]

lemma pull_flat [Fintype I] [DecidableEq I] (e : Equiv.Perm I) :
    pull e (flat I) = flat I := by rw [flat,pull_smul,pull_one]

variable [Fintype A] [DecidableEq A] [Fintype W]

/-- Compress a test to the symmetric subspace before inserting its square. -/
def projectTest (X : Mat (A → W)) : Mat (A → W) := act (symm W A) (symm W A) X

lemma projectTest_psd {X : Mat (A → W)} (hx : X.PosSemidef) :
    (projectTest X).PosSemidef := tr_congr _ hx

lemma projectTest_bound (X : Mat (A → W)) : fnorm (projectTest X) ≤ fnorm X :=
  (fnorm_small_right symm_small.transpose _).trans (fnorm_small_left symm_small _)

lemma symm_row (x y : A → W) (σ : Equiv.Perm A) :
    symm W A (permWord W σ x) y = symm W A x y := by
  have ht : (symm W A * symm W A) (permWord W σ x) y =
      (symm W A * symm W A) x y := symm_invariant ((symm W A).col y) x σ
  rwa [symm_idem] at ht

lemma projectTest_invariant (X : Mat (A → W)) : Invariant (projectTest X) := by
  intro σ
  ext x y
  simp only [projectTest,act,pull_apply,Matrix.mul_apply,transpose_apply,symm_row]

variable [DecidableEq W] {S : Finset A}

/-- The complementary slots carry the normalized identity. -/
def seed (S : Finset A) (X : Mat (Words W S)) : Mat (A → W) :=
  pull (cutWords W S) ((projectTest X * projectTest X) ⊗ₖ flat (Words W Sᶜ))

lemma seed_within (S : Finset A) (X : Mat (Words W S)) (p : Both S) :
    pull (permWord W (within S p)) (seed S X) = seed S X := by
  rw [seed,pull_comp,within_cut,← pull_comp,pull_prod,pull_mul,
    projectTest_invariant,pull_flat]

attribute [local instance] words_nonempty

variable [Nonempty (A → W)]

lemma seed_psd {X : Mat (Words W S)} (hx : X.PosSemidef) : (seed S X).PosSemidef := by
  have hs := projectTest_psd hx
  apply pull_psd
  apply kron_psd _ flat_pd.posSemidef
  simpa only [symm_of_psd hs] using gram_psd (projectTest X)

lemma seed_trace {X : Mat (Words W S)} (hx : X ∈ coneBall _) : (seed S X).trace ≤ 1 := by
  have hs := projectTest_psd hx.1
  rw [seed,trace_pull,trace_kronecker,flat_trace,mul_one]
  have ht := pow_le_pow_left₀ (fnorm_nn _) ((projectTest_bound X).trans hx.2) 2
  rw [fnorm_sq,hs2_tr,symm_of_psd hs,one_pow] at ht
  exact ht

lemma marginal_seed (S : Finset A) (X : Mat (Words W S)) :
    marginal S (seed S X) = projectTest X * projectTest X := by
  rw [seed,marginal_tensor,flat_trace,one_smul]

lemma seed_dominates {n : ℕ} (ha : Fintype.card A ≤ n)
    {X : Mat (Words W S)} (hx : X.PosSemidef) :
    Dom (projectTest X * projectTest X) (marginal S (orbit n (seed S X))) := by
  rw [← marginal_seed S X]
  exact marginal_dom S (orbit_dominates ha S (seed_psd hx) (seed_within S X))

end LogRank.ScaleAlgebra
