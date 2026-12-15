module

public import LogRank.TangentAlgebra.Reindex

/-!
# Control after exposing a different partial partition on each side
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma response_pull (e : K ≃ I) (f : L ≃ J) (R : Mat (I × J)) (Y : Mat L) :
    response (pull (e.prodCongr f) R) Y = pull e (response R (pull f.symm Y)) := by
  apply ip_ext
  intro X
  rw [← probe_response,← ip_pull e.symm X,pull_cancel,← probe_response,
    ← probe_pull e f R,pull_cancel',pull_cancel']

lemma response_mono {R : Mat (I × J)} {P Q : Mat J}
    (hr : R.PosSemidef) (hp : P.PosSemidef) (hq : Q.PosSemidef) (h : Dom P Q) :
    Dom (response R P) (response R Q) := by
  intro v
  have hv := posSemidef_projector v
  have ht := probe_mono hr hv hp hv hq (Dom.refl _) h
  rwa [probe_response,probe_response,ip,ip,symm_of_psd hv,
    trace_mul_comm,trace_mul_comm (projector v),← quad_trace,← quad_trace] at ht

variable {A W : Type} [Fintype A] [DecidableEq A] {S P Q : Finset A}

def mixedSlot (S P Q : Finset A) := (P ∩ S) ∪ (Q ∩ Sᶜ)

lemma mixLeft (S P Q : Finset A) :
    Division (mixedSlot S P Q) (P ∩ S) (Q ∩ Sᶜ) :=
  ⟨Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right,rfl⟩

lemma mixRight (S P Q : Finset A) :
    Division (mixedSlot S P Q)ᶜ (S \ P) (Sᶜ \ Q) := by
  refine ⟨Disjoint.mono sdiff_subset sdiff_subset disjoint_compl_right,?_⟩
  ext i
  by_cases h : i ∈ S <;> simp [mixedSlot,h]

abbrev mixedHalf (W : Type) (S P Q : Finset A) :=
  (halfWords W S P).symm.prodCongr (halfWords W Sᶜ Q).symm

abbrev mixedOrder (W : Type) (S P Q : Finset A) :=
  Equiv.prodProdProdComm (Words W (P ∩ S)) (Words W (Q ∩ Sᶜ))
    (Words W (S \ P)) (Words W (Sᶜ \ Q))

lemma mixed_reindex (S P Q : Finset A) (Z : Mat (A → W)) :
    pull (mixedOrder W S P Q) (pull (mixedHalf W S P Q) (cutOp S Z)) =
    pull (((mixLeft S P Q).words W).symm.prodCongr ((mixRight S P Q).words W).symm)
      (cutOp (mixedSlot S P Q) Z) := by
  unfold cutOp
  rw [pull_comp,pull_comp,pull_comp]
  congr 1
  apply Equiv.symm_bijective.injective
  exact Equiv.ext fun _ => rfl

variable [Fintype W] {Z : Mat (A → W)} {D : Family A W} {n : ℕ}

theorem Controlled.mixed [DecidableEq W] (h : Controlled n D Z)
    (d : Admissible D) (hz : Z.PosSemidef) (S P Q : Finset A) :
    Dom (response (pull (mixedOrder W S P Q) (pull (mixedHalf W S P Q) (cutOp S Z)))
      (assemble n D (S \ P) ⊗ₖ assemble n D (Sᶜ \ Q)))
      ((4 * limit n (mixedSlot S P Q).card) • 1) := by
  rw [mixed_reindex,response_pull,Equiv.symm_symm]
  have hu := response_mono (pull_psd (cutWords W (mixedSlot S P Q)).symm hz)
    ((mixRight S P Q).combine_psd (assemble_pd n d _).posSemidef
      (assemble_pd n d _).posSemidef)
    (assemble_pd n d _).posSemidef (assemble_split n d (mixRight S P Q))
  have hv := dom_pull ((mixLeft S P Q).words W).symm (hu.trans (h _))
  rwa [pull_smul,pull_one] at hv

lemma Profile.across_right (d : Profile D) {p : Blocks A} (hp : p ∈ crossings S) :
    ptr (acrossBlocks D S p) = onSlice D Sᶜ p := by
  obtain ⟨ρ,rfl⟩ := d.origin
  exact ptr_blocks ρ hp (Division.slices _ _) rfl rfl rfl

lemma Profile.across_left (d : Profile D) {p : Blocks A} (hp : p ∈ crossings S) :
    ptr (turn (acrossBlocks D S p)) = onSlice D S p := by
  obtain ⟨ρ,rfl⟩ := d.origin
  exact ptr_blocks_left ρ hp (Division.slices _ _) rfl rfl rfl

end LogRank.TangentAlgebra

