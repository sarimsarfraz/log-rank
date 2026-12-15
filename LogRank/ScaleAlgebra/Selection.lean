module

public import LogRank.ScaleAlgebra.Simultaneous

/-!
# Selecting all the matrix weights simultaneously
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {n : ℕ}

/-- The three structural properties used in the dual certificate. -/
structure Qualified (D : Family A W) : Prop where
  adm : Admissible D
  natural : Natural D
  derived : ∃ Z, Derived D Z

variable [DecidableEq W] [DecidableEq V] [Nonempty (A → W)] [Nonempty (B → V)] [Fintype I]

lemma qualified_trial {C : I → Finset A} {X : Tests C W}
    (hi : Fintype.card I ≤ 2^n) (hx : Valid C X) : Qualified (trialFamily n hx) :=
  ⟨trial_valid hi hx,trial_natural _ _,_,trial_derived _ _⟩

abbrev Scenarios (C : I → Finset A) (T : I → Finset B) (W V : Type)
    [Fintype W] [Fintype V] :=
  Domain (fun i => Words W (C i)) (fun i => Words V (T i))

variable {C : I → Finset A} {T : I → Finset B} {F : Matrix (A → W) (B → V) ℝ}

def leftFamily (n : ℕ) (p : Scenarios C T W V) : Family A W :=
  trialFamily n (C := C) (X := p.val.1) p.property.1

def rightFamily (n : ℕ) (p : Scenarios C T W V) : Family B V :=
  trialFamily n (C := T) (X := p.val.2) p.property.2

omit [Fintype B] [DecidableEq V] [Nonempty (B → V)] in
lemma left_ok (hi : Fintype.card I ≤ 2^n) (p : Scenarios C T W V) :
    Qualified (leftFamily n p) := qualified_trial (X := p.val.1) hi p.property.1

omit [Fintype A] [DecidableEq W] [Nonempty (A → W)] in
lemma right_ok (hi : Fintype.card I ≤ 2^n) (p : Scenarios C T W V) :
    Qualified (rightFamily n p) := qualified_trial (X := p.val.2) hi p.property.2

def trialTest (n : ℕ) (F : Matrix (A → W) (B → V) ℝ) (p : Scenarios C T W V) :=
  witness (whole n (leftFamily n p)) (whole n (rightFamily n p)) F

def trialForm (n : ℕ) (F : Matrix (A → W) (B → V) ℝ) (p : Scenarios C T W V)
    (i : I) : Mat (Words W (C i) × Words V (T i)) :=
  form n (leftFamily n p) (rightFamily n p) (trialTest n F p) (C i) (T i)

lemma trialForm_psd (hi : Fintype.card I ≤ 2^n) (F : Matrix (A → W) (B → V) ℝ)
    (p : Scenarios C T W V) (i : I) : (trialForm n F p i).PosSemidef :=
  form_psd n (left_ok hi p).adm (right_ok hi p).adm _ _ _

lemma trialForm_continuous (C : I → Finset A) (T : I → Finset B)
    (hi : Fintype.card I ≤ 2^n) (hne : F ≠ 0) (i : I) :
    Continuous fun p : Scenarios C T W V => trialForm n F p i := by
  have hl (S : Finset A) : Continuous fun p : Scenarios C T W V => leftFamily n p S :=
    continuous_trialFamily (X := fun p : Scenarios C T W V => p.val.1)
      hi continuous_first (fun p => p.property.1) S
  have hr (U : Finset B) : Continuous fun p : Scenarios C T W V => rightFamily n p U :=
    continuous_trialFamily (X := fun p : Scenarios C T W V => p.val.2)
      hi continuous_second (fun p => p.property.2) U
  exact continuous_form n hl hr
    (continuous_witness (continuous_whole n hl) (continuous_whole n hr)
      (fun p => whole_pd n (left_ok hi p).adm) (fun p => whole_pd n (right_ok hi p).adm) hne)
    (C i) (T i)

lemma trialForm_value (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n)
    (hi : Fintype.card I ≤ 2^n) (hf : BiSymmetric F) (hne : F ≠ 0)
    (p : Scenarios C T W V) (i : I) :
    probe (trialForm n F p i) (p.val.1 i) (p.val.2 i) ≤ threshold n (C i).card (T i).card := by
  have d := left_ok hi p
  have e := right_ok hi p
  exact covered_test d.adm e.adm
    (witness_symmetry hf (d.natural.whole_invariant n) (e.natural.whole_invariant n))
    (witness_norm (whole_pd n d.adm) (whole_pd n e.adm) hne)
    (p.property.1 i).1 (p.property.2 i).1
    (trial_covers (X := p.val.1) ha p.property.1 i) (trial_covers (X := p.val.2) hb p.property.2 i)

attribute [local instance] words_nonempty

theorem selected (C : I → Finset A) (T : I → Finset B) (ha : Fintype.card A ≤ n)
    (hb : Fintype.card B ≤ n) (hi : Fintype.card I ≤ 2^n) (hf : BiSymmetric F)
    (hne : F ≠ 0) :
    ∃ p : Scenarios C T W V, ∀ (i : I) (X : Mat (Words W (C i))), X.PosSemidef →
      ∀ Y : Mat (Words V (T i)), Y.PosSemidef →
      probe (trialForm n F p i) X Y ≤
        2 * threshold n (C i).card (T i).card * fnorm X * fnorm Y :=
  simultaneous_response (U := fun i => Words W (C i)) (V := fun i => Words V (T i))
    (fun i => threshold n (C i).card (T i).card) (fun _ => threshold_pos _ _ _)
    (trialForm n F) (trialForm_psd hi F) (trialForm_continuous C T hi hne)
    (trialForm_value ha hb hi hf hne)

theorem choose_weights (hn : Fintype.card A + Fintype.card B = n)
    (hf : BiSymmetric F) (hne : F ≠ 0) :
    ∃ (D : Family A W) (E : Family B V), Qualified D ∧ Qualified E ∧
      TestBound n D E (witness (whole n D) (whole n E) F) := by
  have hi : Fintype.card (Finset A × Finset B) ≤ 2^n := by
    rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_finset,← pow_add,hn]
  obtain ⟨p,hp⟩ := selected (Prod.fst : Finset A × Finset B → _) Prod.snd
    (by omega) (by omega) hi hf hne
  refine ⟨leftFamily n p,rightFamily n p,left_ok hi p,right_ok hi p,?_⟩
  intro S T X hx Y hy
  have ht := hp (S,T) X hx Y hy
  rw [trialForm,form_probe] at ht
  exact ht

#print axioms choose_weights

end LogRank.ScaleAlgebra
