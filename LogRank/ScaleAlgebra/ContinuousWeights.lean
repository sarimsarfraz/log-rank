module

public import LogRank.ScaleAlgebra.Continuity

/-!
# Continuous dependence of trial weights and cut forms on the tests
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I T : Type} [TopologicalSpace T] [DecidableEq A]
  {D : T → Family A W} {n : ℕ}

lemma continuous_blockEntry (hd : ∀ C, Continuous fun t => D t C)
    (E C : Finset A) (x y : Words W E) :
    Continuous fun t => blockEntry (D t) E C x y := by
  by_cases h : C ⊆ E
  · simp only [blockEntry_of_subset _ h]
    exact (hd C).matrix_elem _ _
  simp only [blockEntry,dite_eq_right h]
  exact continuous_const

lemma continuous_blockTensor (hd : ∀ C, Continuous fun t => D t C) (E : Finset A)
    (p : Blocks A) : Continuous fun t => blockTensor (D t) E p :=
  continuous_matrix fun x y => continuous_finsetProd _ fun C _ =>
    continuous_blockEntry hd E C x y

variable [Fintype A]

lemma continuous_assemble (n : ℕ) (hd : ∀ C, Continuous fun t => D t C)
    (E : Finset A) : Continuous fun t => assemble n (D t) E :=
  continuous_finsetSum _ fun p _ => (continuous_const (y := coeff n p ^ 2)).smul (continuous_blockTensor hd E p)

lemma continuous_whole (n : ℕ) (hd : ∀ C, Continuous fun t => D t C) :
    Continuous fun t => whole n (D t) := continuous_pull _ (continuous_assemble n hd _)

variable [Fintype W]

lemma continuous_marginal (E : Finset A) {Z : T → Mat (A → W)} (hz : Continuous Z) :
    Continuous fun t => marginal E (Z t) :=
  continuous_ptr (continuous_turn (continuous_pull _ hz))

lemma continuous_form [Fintype B] [DecidableEq B] [Fintype V]
    {E : T → Family B V} {G : T → Matrix (A → W) (B → V) ℝ}
    (n : ℕ) (hd : ∀ C, Continuous fun t => D t C) (he : ∀ C, Continuous fun t => E t C)
    (hg : Continuous G) (S : Finset A) (U : Finset B) :
    Continuous fun t => form n (D t) (E t) (G t) S U :=
  continuous_density (hg.matrix_submatrix _ _) (continuous_assemble n hd _)
    (continuous_assemble n he _)

variable [DecidableEq W]

lemma continuous_seed (S : Finset A) {X : T → Mat (Words W S)} (hx : Continuous X) :
    Continuous fun t => seed S (X t) := by
  have hs : Continuous fun t => projectTest (X t) := continuous_act continuous_const
    continuous_const hx
  exact continuous_pull _ (continuous_kron (hs.matrix_mul hs) continuous_const)

omit [Fintype W] [DecidableEq W] in
lemma continuous_orbit (n : ℕ) {Z : T → Mat (A → W)} (hz : Continuous Z) :
    Continuous fun t => orbit n (Z t) :=
  (continuous_const (y := (2:ℝ)^n / (Fintype.card (Equiv.Perm A):ℝ))).smul
    (continuous_finsetSum univ fun σ _ => continuous_pull (permWord W σ) hz)

variable [Fintype I] {C : I → Finset A} {X : T → Tests C W}

lemma continuous_trial (n : ℕ) (hx : ∀ i, Continuous fun t => X t i) :
    Continuous fun t => trial n C (X t) :=
  (continuous_const (y := portion n)).smul ((continuous_const (y := flat (A → W))).add
    (continuous_finsetSum univ fun i _ =>
    continuous_orbit n (continuous_seed (C i) (hx i))))

theorem continuous_trialFamily [Nonempty (A → W)] (hi : Fintype.card I ≤ 2^n)
    (hx : ∀ i, Continuous fun t => X t i) (hv : ∀ t, Valid C (X t)) (E : Finset A) :
    Continuous fun t => trialFamily n (hv t) E :=
  continuous_root (continuous_marginal E (continuous_trial n hx))
    (fun t => (marginal_pd E (trial_pd n (hv t))).posSemidef)
    (fun t => by rw [marginal_trace]; exact trial_trace hi (hv t))

end LogRank.ScaleAlgebra
