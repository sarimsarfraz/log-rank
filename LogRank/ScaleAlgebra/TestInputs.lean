module

public import LogRank.ScaleAlgebra.Regroup

/-!
# The energy bounds after separating the two crossing supports
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {S L : Finset A} {T M : Finset B}
  {p : Blocks A} {q : Blocks B} {n : ℕ}
  {D : Family A W} {E : Family B V} {G : Matrix (A → W) (B → V) ℝ}

lemma outside_psd (n : ℕ) (d : Admissible D) (S L : Finset A) :
    (outsideSum n D S L).PosSemidef :=
  (Division.outside L S).combine_psd (assemble_pd _ d _).posSemidef
    (assemble_pd _ d _).posSemidef

lemma outside_dom (n : ℕ) (d : Admissible D) (S L : Finset A) :
    Dom (outsideSum n D S L) (assemble n D Lᶜ) := assemble_split n d (Division.outside _ _)

lemma outside_test (d : Admissible D) (e : Admissible E) (h : TestBound n D E G)
    (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (X : Mat (Words W L)) (hx : X.PosSemidef) (Y : Mat (Words V M)) (hy : Y.PosSemidef) :
    energy (cutAt L M G) (X ⊗ₖ outsideSum n D S L) (Y ⊗ₖ outsideSum n E T M) ≤
      2 * threshold n L.card M.card * fnorm X * fnorm Y := by
  have a := (assemble_pd n d Lᶜ).posSemidef
  have b := (assemble_pd n e Mᶜ).posSemidef
  have c := outside_psd n d S L
  have f := outside_psd n e T M
  exact (energy_mono _ (kron_psd hx a) (kron_psd hy f)
    (kron_dom hx c hx a (Dom.refl _) (outside_dom _ d _ _))
    (kron_dom hy f hy b (Dom.refl _) (outside_dom _ e _ _))).trans (h _ _ X hx Y hy)

lemma separate_test (d : Admissible D) (e : Admissible E) (h : TestBound n D E G)
    (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (X : Mat (innerSlots W S L)) (hx : X.PosSemidef)
    (Y : Mat (innerSlots V T M)) (hy : Y.PosSemidef) :
    energy (separate S T L M G) (X ⊗ₖ freePair n D S L) (Y ⊗ₖ freePair n E T M) ≤
      2 * threshold n L.card M.card * fnorm X * fnorm Y := by
  rw [separate_cut,energy_pull,Equiv.symm_symm,Equiv.symm_symm,pull_freePair,pull_freePair]
  have hh := outside_test d e h S T L M _ (pull_psd ((Division.slices L S).words W) hx)
    _ (pull_psd ((Division.slices M T).words V) hy)
  simpa only [pull,fnorm_via] using hh

def halfWeight (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) :=
  onSlice D S p ⊗ₖ assemble n D (S \ covered p)

def halfCost (n : ℕ) (D : Family A W) (E : Family B V) (S : Finset A) (T : Finset B)
    (p : Blocks A) (q : Blocks B) (w : Matrix (Words W S) (Words V T) ℝ) :=
  energy (separateHalf S T (covered p) (covered q) w) (halfWeight n D S p) (halfWeight n E T q)

lemma halfWeight_psd (n : ℕ) (d : Admissible D) (hp : p ∈ crossings S) :
    (halfWeight n D S p).PosSemidef :=
  kron_psd (onSlice_pd d hp).posSemidef (assemble_pd _ d _).posSemidef

lemma halfCost_nonneg (n : ℕ) (d : Admissible D) (e : Admissible E) (hp : p ∈ crossings S)
    (hq : q ∈ crossings T) (w : Matrix (Words W S) (Words V T) ℝ) :
    0 ≤ halfCost n D E S T p q w :=
  energy_nonneg _ (halfWeight_psd _ d hp) (halfWeight_psd _ e hq)

lemma halfCost_le (n : ℕ) (d : Admissible D) (e : Admissible E) (hp : p ∈ crossings S)
    (hq : q ∈ crossings T) (w : Matrix (Words W S) (Words V T) ℝ) :
    coeff n (sliced S p)^2 * coeff n (sliced T q)^2 * halfCost n D E S T p q w ≤
      energy w (assemble n D S) (assemble n E T) := by
  have ht := energy_mono (separateHalf S T (covered p) (covered q) w)
    (pull_psd _ (assemble_pd n d S).posSemidef)
    ((halfWeight_psd n e hq).smul (sq_nonneg _))
    (pull_slice n d hp) (pull_slice n e hq)
  rw [energy_scale,separateHalf,energy_via] at ht
  exact ht

end LogRank.ScaleAlgebra
