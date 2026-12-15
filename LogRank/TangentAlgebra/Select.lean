module

public import LogRank.TangentAlgebra.Weights

/-!
# Simultaneous selection for every cut of a symmetric tensor
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open scoped Matrix.Norms.Frobenius
variable {A W V : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype V]
  {Z : Mat (A → W)} {D : Family A W} {n : ℕ}

lemma ip_dom {I : Type} [Fintype I] {X Y Z : Mat I} (hz : Z.PosSemidef)
    (h : Dom X Y) : ip Z X ≤ ip Z Y := by
  rw [ip,ip,symm_of_psd hz,trace_mul_comm,trace_mul_comm Z]
  exact h.pair hz

lemma ip_pull {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (X Y : Mat J) :
    ip (pull e X) (pull e Y) = ip X Y := ip_via e e X Y

lemma cut_limit {S : Finset A} {X : Mat (Words W S)}
    (d : Admissible D) (hz : Z.PosSemidef)
    (he : ip Z (whole n D) = 1) (hx : X.PosSemidef)
    (h : Dom (portion n • X) (D S)) :
    ip (effect n D Z S) X ≤ limit n S.card := by
  have h₁ := kron_dom (hx.smul (portion_pos n).le) (assemble_pd n d Sᶜ).posSemidef
    (d.pd _).posSemidef (assemble_pd n d _).posSemidef h (Dom.refl _)
  have h₂ : Dom ((portion n * blockWeight n S.card^2) •
      (X ⊗ₖ assemble n D Sᶜ)) (pull (cutWords W S).symm (whole n D)) := by
    apply pull_dom (cutWords W S)
    rw [pull_cancel',whole,← all_cut,← pull_comp]
    apply dom_pull
    refine Dom.trans ?_ (retain_one n d S)
    apply dom_pull
    rw [smul_kronecker,mul_comm,← smul_smul,← smul_kronecker]
    exact h₁.scale (sq_nonneg _)
  have hu := ip_dom (pull_psd (cutWords W S).symm hz) h₂
  rw [ip_pull,he,ip_smul_right] at hu
  rw [limit,← one_div,le_div_iff₀ (mul_pos (portion_pos n) (pow_pos (blockWeight_pos _ _) _)),
    effect_pair,mul_comm]
  exact hu

abbrev Candidates (A W : Type) [DecidableEq A] [Fintype W] := ↥(testSpace fun S : Finset A => Words W S)

variable [DecidableEq W] [Nonempty (A → W)]

def weights (n : ℕ) (X : Candidates A W) : Family A W :=
  marginals (trial n id X.val)

lemma weights_profile (ha : Fintype.card A ≤ n) (X : Candidates A W) :
    Profile (weights n X) := by
  have hi : Fintype.card (Finset A) ≤ 2^n := by
    rw [Fintype.card_finset]
    exact Nat.pow_le_pow_right (by norm_num) ha
  exact profile_marginals (trial_pd (C := id) (X := X.val) n X.property)
    (trial_trace (C := id) (X := X.val) hi X.property)

lemma weights_covered (ha : Fintype.card A ≤ n) (X : Candidates A W) (S : Finset A) :
    Dom (portion n • (projectTest (X.val S) * projectTest (X.val S))) (weights n X S) := by
  refine ((seed_dominates ha (X.property S).1).scale (portion_pos n).le).trans ?_
  rw [← marginal_scale]
  exact marginal_dom _ (trial_dom (C := id) (X := X.val) n X.property S)

omit [Nonempty (A → W)] in
lemma weights_continuous (n : ℕ) (S : Finset A) :
    Continuous fun X : Candidates A W => weights n X S := by
  apply continuous_marginal
  exact continuous_trial (C := id) (X := fun X : Candidates A W => X.val) n fun i =>
    (continuous_apply i).comp continuous_subtype_val

variable [DecidableEq V] {F : Matrix (A → W) V ℝ}

def normalized (n : ℕ) (F : Matrix (A → W) V ℝ) (X : Candidates A W) :=
  witness (whole n (weights n X)) 1 F

def tested (n : ℕ) (F : Matrix (A → W) V ℝ) (X : Candidates A W) (S : Finset A) :=
  effect n (weights n X) (normalized n F X * (normalized n F X)ᵀ) S

lemma tested_psd (ha : Fintype.card A ≤ n) (F : Matrix (A → W) V ℝ)
    (X : Candidates A W) (S : Finset A) : (tested n F X S).PosSemidef :=
  effect_psd (weights_profile ha X).adm (cogram_psd _) _ _

lemma tested_continuous (ha : Fintype.card A ≤ n) (hf : F ≠ 0) (S : Finset A) :
    Continuous fun X : Candidates A W => tested n F X S := by
  have hn : Continuous (normalized n F : Candidates A W → _) :=
    continuous_witness (continuous_whole n (weights_continuous n))
      (continuous_const (y := (1 : Mat V)))
      (fun X => whole_pd n (weights_profile ha X).adm) (fun _ => PosDef.one) hf
  exact continuous_response (continuous_pull _ (hn.matrix_mul hn.matrix_transpose))
    (continuous_assemble n (weights_continuous n) Sᶜ)

lemma test_value (ha : Fintype.card A ≤ n) (hf : F ≠ 0) (X : Candidates A W) (S : Finset A) :
    ip (tested n F X S) (projectTest (X.val S) * projectTest (X.val S)) ≤ limit n S.card := by
  have hd := (weights_profile ha X).adm
  refine cut_limit hd (cogram_psd _) ?_ ?_ (weights_covered ha X S)
  · rw [ip_cogram]
    have he := witness_norm (whole_pd n hd) PosDef.one hf
    rwa [energy,act,transpose_one,Matrix.mul_one] at he
  have hu := projectTest_psd (X.property S).1
  simpa only [symm_of_psd hu] using gram_psd (projectTest (X.val S))

theorem select (ha : Fintype.card A ≤ n) (hs : SymmetricRows F) (hf : F ≠ 0) :
    ∃ X : Candidates A W, Controlled n (weights n X)
      (normalized n F X * (normalized n F X)ᵀ) := by
  let u : Candidates A W → Candidates A W := fun X =>
    ⟨fun S => powerTest (limit n S.card) (tested n F X S),
      fun S => powerTest_valid (limit_pos _ _) (tested_psd ha F X S)⟩
  have hu : Continuous u := by
    apply Continuous.subtype_mk
    exact continuous_pi fun S =>
      (powerTest_continuous (limit_pos _ _)).comp (tested_continuous ha hf S)
  obtain ⟨X,hX⟩ := Brouwer.fixed_point (testSpace_compact _) (testSpace_convex _)
    (testSpace_nonempty _) u hu
  refine ⟨X,fun S => powerTest_bound (limit_pos _ _) (tested_psd ha F X S) ?_⟩
  have hh : X.val S = powerTest (limit n S.card) (tested n F X S) :=
    congrArg (fun X : Candidates A W => X.val S) hX.symm
  have hn : SymmetricRows (normalized n F X) :=
    hs.witness ((trial_invariant _ _ _).marginals.whole_invariant _)
  have hp : projectTest (powerTest (limit n S.card) (tested n F X S)) =
      powerTest (limit n S.card) (tested n F X S) :=
    projected_powerTest hn n (weights_profile ha X).adm S
  have ht := test_value ha hf X S
  rwa [hh,hp] at ht

end LogRank.TangentAlgebra

