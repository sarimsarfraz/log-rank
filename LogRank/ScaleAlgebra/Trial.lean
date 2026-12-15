module

public import LogRank.ScaleAlgebra.Seed

/-!
# A simultaneous choice of a density for all test slots
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {A W I : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype I] {n : ℕ}

/-- A matrix test at each of a family of slot subsets. Repetitions of a
subset are permitted, as the test can also depend on the other side. -/
abbrev Tests (C : I → Finset A) (W : Type) := (i : I) → Mat (Words W (C i))

def Valid (C : I → Finset A) (X : Tests C W) := ∀ i, X i ∈ coneBall _

def trial (n : ℕ) (C : I → Finset A) (X : Tests C W) : Mat (A → W) :=
  portion n • (flat (A → W) + ∑ i, orbit n (seed (C i) (X i)))

variable {C : I → Finset A} {X : Tests C W}

lemma trial_invariant (n : ℕ) (C : I → Finset A) (X : Tests C W) :
    Invariant (trial n C X) := by
  intro σ
  have hh (Y Z : Mat (A → W)) :
      pull (permWord W σ) (Y + Z) = pull (permWord W σ) Y + pull (permWord W σ) Z := rfl
  rw [trial,pull_smul,hh,pull_flat,pull_sum]
  simp_rw [orbit_invariant _ _ σ]

variable [Nonempty (A → W)]

lemma trial_pd (n : ℕ) (hx : Valid C X) : (trial n C X).PosDef := by
  exact (flat_pd.add_posSemidef
    (posSemidef_sum _ fun i _ => orbit_psd _ (seed_psd (hx i).1))).smul (portion_pos _)

lemma trial_trace (hi : Fintype.card I ≤ 2^n) (hx : Valid C X) : (trial n C X).trace ≤ 1 := by
  rw [trial,trace_smul,trace_add,flat_trace,trace_sum,smul_eq_mul,portion,
    inv_mul_le_iff₀ (by positivity),mul_one]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i : I, (2:ℝ)^n := sum_le_sum fun i _ => by
      rw [orbit_trace]
      exact mul_le_of_le_one_right (by positivity) (seed_trace (hx i))
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm 2 n,pow_mul,sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

lemma trial_dom (n : ℕ) (hx : Valid C X) (i : I) :
    Dom (portion n • orbit n (seed (C i) (X i))) (trial n C X) := by
  apply Dom.scale _ (portion_pos n).le
  intro v
  rw [quad_plus,quad_sum]
  exact (single_le_sum (f := fun j => quad (orbit n (seed (C j) (X j))) v)
    (fun j _ => quad_nonneg (orbit_psd _ (seed_psd (hx j).1)) v) (mem_univ i)).trans
    (le_add_of_nonneg_left (quad_nonneg flat_pd.posSemidef _))

/-- Take positive roots of all the marginals of the trial density. -/
def trialFamily (n : ℕ) (hx : Valid C X) : Family A W := derivedFamily (trial_pd n hx)

lemma trial_valid (hi : Fintype.card I ≤ 2^n) (hx : Valid C X) :
    Admissible (trialFamily n hx) :=
  derived_admissible (trial_pd n hx) (trial_trace hi hx)

lemma trial_natural (n : ℕ) (hx : Valid C X) : Natural (trialFamily n hx) :=
  (trial_invariant _ _ _).derived _

lemma trial_derived (n : ℕ) (hx : Valid C X) : Derived (trialFamily n hx) (trial n C X) :=
  derived_family _

/-- Positive square-root monotonicity transfers the contribution of a
test's orbit into the corresponding factor of the assembled weight. -/
theorem trial_covers (ha : Fintype.card A ≤ n) (hx : Valid C X) (i : I) :
    Dom (√(portion n) • projectTest (X i)) (trialFamily n hx (C i)) := by
  have hf := portion_pos n
  have ht : (trialFamily n hx (C i)).PosSemidef :=
    root_psd (marginal_pd (C i) (trial_pd n hx)).posSemidef
  apply square_dom ((projectTest_psd (hx i).1).smul (sqrt_nonneg _)) ht
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,sq_sqrt hf.le,
    trial_derived n hx (C i)]
  refine ((seed_dominates ha (hx i).1).scale hf.le).trans ?_
  rw [← marginal_scale]
  exact marginal_dom _ (trial_dom n hx i)

#print axioms trial_covers

end LogRank.ScaleAlgebra
