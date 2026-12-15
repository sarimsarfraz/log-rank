module

public import LogRank.TangentAlgebra.Cross

/-!
# Coordinate changes for the two mixed halves
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I J K L U V W T : Type}

lemma probe_reindex [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype U] [Fintype V] [Fintype W] [Fintype T]
    (u : U ≃ I) (v : V ≃ J) (w : W ≃ K) (t : T ≃ L)
    (D : Mat (I × J)) (E : Mat (K × L)) (X : Mat (I × K)) (Y : Mat (J × L)) :
    probe (interleave D E) X Y =
      probe (interleave (pull (u.prodCongr v) D) (pull (w.prodCongr t) E))
        (pull (u.prodCongr w) X) (pull (v.prodCongr t) Y) := by
  rw [← interleave_pull,probe_pull]

lemma probe_scale (D : Mat (I × J)) (E : Mat (K × L)) (a b : ℝ) :
    interleave (a • D) (b • E) = (a*b) • interleave D E := by
  ext ⟨⟨i,k⟩,⟨j,l⟩⟩ ⟨⟨i',k'⟩,⟨j',l'⟩⟩
  simp only [interleave_entry,Matrix.smul_apply,smul_eq_mul]
  ring

variable {A : Type} [Fintype A] [DecidableEq A]

abbrev cutOp (S : Finset A) (D : Mat (A → W)) := pull (cutWords W S).symm D

lemma cutOp_apply (S : Finset A) (D : Mat (A → W)) (x y : A → W) :
    cutOp S D (cutWords W S x) (cutWords W S y) = D x y := by
  simp only [cutOp,pull_apply,Equiv.symm_apply_apply]

def acrossCut (W : Type) (S : Finset A) :
    ((A → W) × (A → W)) ≃ ((Words W S × Words W Sᶜ) × (Words W Sᶜ × Words W S)) :=
  ((cutWords W S).prodCongr ((cutWords W S).trans (Equiv.prodComm _ _))).trans
    (Equiv.prodProdProdComm _ _ _ _)

def swapped (S : Finset A) (Z : Mat (A → W)) :=
  pull (shuffle W (exchange S)) (Z ⊗ₖ Z)

lemma swapped_pair [Fintype W] (S : Finset A) (D E Z : Mat (A → W)) :
    ip (D ⊗ₖ E) (swapped S Z) =
      probe (interleave (cutOp S D) (turn (cutOp S E))) (cutOp S Z) (turn (cutOp S Z)) := by
  rw [probe,ip_sum,ip_sum]
  refine Fintype.sum_equiv (acrossCut W S) _ _ fun ⟨x,y⟩ => ?_
  refine Fintype.sum_equiv (acrossCut W S) _ _ fun ⟨x',y'⟩ => ?_
  rw [swapped,pull_apply,kron_entry,kron_entry]
  conv_lhs =>
    simp only [← cutOp_apply S D,← cutOp_apply S E,← cutOp_apply S Z,
      exchange_cut_left,exchange_cut_right]
  rfl

abbrev halves (W : Type) (S P : Finset A) :=
  ((halfWords W S P).prodCongr (halfWords W Sᶜ P)).symm

lemma halves_pull (S : Finset A) (P : Finset A) (X : Mat (A → W)) :
    pull (halves W S P) (cutOp S X) =
      pull (Equiv.prodProdProdComm _ _ _ _) (pull (regroup W S P).symm X) := by
  apply pull_injective (halves W S P).symm
  rw [pull_cancel]
  apply pull_injective (cutWords W S)
  rw [cutOp,pull_cancel',pull_comp,pull_comp]
  change X = pull (regroup W S P) (pull (regroup W S P).symm X)
  rw [pull_cancel']

lemma side_halves (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) :
    pull (halves W S (covered p)) (cutOp S (sideTerm n D S p)) =
      coeff n p ^ 2 • interleave (acrossBlocks D S p)
        (assemble n D (S \ covered p) ⊗ₖ assemble n D (Sᶜ \ covered p)) := by
  rw [halves_pull,pull_sideTerm,pull_smul]
  rfl

lemma other_halves (n : ℕ) (D : Family A W) (S : Finset A) (q : Blocks A) :
    pull ((halfWords W Sᶜ (covered q)).symm.prodCongr (halfWords W S (covered q)).symm)
      (turn (cutOp S (sideTerm n D S q))) =
      coeff n q ^ 2 • interleave (turn (acrossBlocks D S q))
        (assemble n D (Sᶜ \ covered q) ⊗ₖ assemble n D (S \ covered q)) := by
  change turn (pull (halves W S (covered q)) (cutOp S (sideTerm n D S q))) = _
  rw [side_halves]
  change coeff n q ^ 2 • turn (interleave _ _) = _
  rw [interleave_turn,turn_kron]

end LogRank.TangentAlgebra

