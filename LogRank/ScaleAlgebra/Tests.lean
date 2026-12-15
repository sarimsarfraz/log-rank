module

public import LogRank.ScaleAlgebra.Projection

/-!
# The family of bilinear forms associated to the cuts
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {D : Family A W} {E : Family B V} {n : ℕ}
  {S : Finset A} {T : Finset B} {G : Matrix (A → W) (B → V) ℝ}

def form (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) : Mat (Words W S × Words V T) :=
  density (cutAt S T G) (assemble n D Sᶜ) (assemble n E Tᶜ)

lemma form_psd (n : ℕ) (d : Admissible D) (e : Admissible E)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) :
    (form n D E G S T).PosSemidef := density_psd _
      (assemble_pd _ d _).posSemidef (assemble_pd _ e _).posSemidef

lemma form_probe (n : ℕ) (D : Family A W) (E : Family B V)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B)
    (X : Mat (Words W S)) (Y : Mat (Words V T)) :
    probe (form n D E G S T) X Y =
      energy (cutAt S T G) (X ⊗ₖ assemble n D Sᶜ) (Y ⊗ₖ assemble n E Tᶜ) :=
  probe_density _ _ _ _ _

lemma energy_whole (n : ℕ) (D : Family A W) (E : Family B V)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) :
    energy (cutAt S T G) (pull (cutWords W S).symm (whole n D))
      (pull (cutWords V T).symm (whole n E)) = energy G (whole n D) (whole n E) :=
  energy_via _ _ _ _ _

/-- The positive pair whose contribution was included in the two trial
densities has controlled value before regularization. -/
lemma covered_test (d : Admissible D) (e : Admissible E)
    (hg : BiSymmetric G) (he : energy G (whole n D) (whole n E) = 1)
    {X : Mat (Words W S)} {Y : Mat (Words V T)} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hX : Dom (√(portion n) • projectTest X) (D S))
    (hY : Dom (√(portion n) • projectTest Y) (E T)) :
    probe (form n D E G S T) X Y ≤ threshold n S.card T.card := by
  have hh := energy_mono (cutAt S T G) (pull_psd _ (whole_pd n d).posSemidef)
    (kron_psd ((projectTest_psd hy).smul (unitFactor_pos n T.card).le)
      (assemble_pd n e _).posSemidef)
    (cut_lower n d (projectTest_psd hx) hX) (cut_lower n e (projectTest_psd hy) hY)
  rw [energy_whole,he,smul_kronecker,smul_kronecker,energy_scale,hg.cut_energy,
    unitFactor_product] at hh
  rw [form_probe,threshold,← one_div,le_div_iff₀, mul_comm]
  · exact hh
  exact mul_pos (mul_pos (portion_pos _) (pow_pos (blockWeight_pos _ _) _))
    (pow_pos (blockWeight_pos _ _) _)

/-- Uniform upper bounds on all the bilinear forms at once. -/
def TestBound (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ) : Prop :=
  ∀ (S : Finset A) (T : Finset B) (X : Mat (Words W S)), X.PosSemidef →
    ∀ Y : Mat (Words V T), Y.PosSemidef →
      energy (cutAt S T G) (X ⊗ₖ assemble n D Sᶜ) (Y ⊗ₖ assemble n E Tᶜ) ≤
        2 * threshold n S.card T.card * fnorm X * fnorm Y

omit [Fintype W] in
lemma assemble_trivial (n : ℕ) (D : Family A W) {S : Finset A} (hs : S = ∅)
    (x y : Words W S) : assemble n D S x y = 1 := by
  subst S
  rw [assemble_empty,Subsingleton.elim x y,Matrix.one_apply_eq]

omit [Fintype W] in
lemma all_extension (n : ℕ) (D : Family A W) (X : Mat (A → W)) :
    pull (cutWords W univ) (pull (allWords A W).symm X ⊗ₖ assemble n D univᶜ) = X := by
  ext x y
  rw [pull_apply,kron_entry,assemble_trivial n D (by simp),mul_one]
  rfl

theorem TestBound.small (h : TestBound n D E G) :
    Small (gain n (Fintype.card A) (Fintype.card B) • G) := by
  apply small_of_energy G (gain_threshold n _ _)
  intro X hx Y hy
  have hh := h univ univ _ (pull_psd (allWords A W).symm hx) _
    (pull_psd (allWords B V).symm hy)
  change energy (via (cutWords W univ).symm (cutWords V univ).symm G) _ _ ≤ _ at hh
  rw [energy_pull,Equiv.symm_symm,Equiv.symm_symm,all_extension,all_extension,
    card_univ,card_univ] at hh
  simpa only [pull,fnorm_via] using hh

end LogRank.ScaleAlgebra
