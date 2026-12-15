module

public import LogRank.TangentAlgebra.Certificate

/-!
# Trace over one pair of halves in a crossed product
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I J K L U V W T H N : Type}

lemma interleave_entry (D : Mat (I × J)) (E : Mat (K × L))
    (i i' : I) (j j' : J) (k k' : K) (l l' : L) :
    interleave D E ((i,k),(j,l)) ((i',k'),(j',l')) =
      D (i,j) (i',j') * E (k,l) (k',l') := rfl

lemma interleave_pull (D : Mat (I × J)) (E : Mat (K × L))
    (u : U ≃ I) (v : V ≃ J) (w : W ≃ K) (t : T ≃ L) :
    pull ((u.prodCongr w).prodCongr (v.prodCongr t)) (interleave D E) =
      interleave (pull (u.prodCongr v) D) (pull (w.prodCongr t) E) := rfl

lemma interleave_pair (D : Mat (I × J)) (E : Mat (K × L)) (A : Mat U) (B : Mat V)
    (C : Mat W) (F : Mat T) :
    pull ((Equiv.prodProdProdComm I K U W).prodCongr (Equiv.prodProdProdComm J L V T))
      (interleave (interleave D (A ⊗ₖ B)) (interleave E (C ⊗ₖ F))) =
    interleave (interleave D E) ((A ⊗ₖ C) ⊗ₖ (B ⊗ₖ F)) := by
  ext ⟨⟨⟨i,k⟩,⟨u,w⟩⟩,⟨⟨j,l⟩,⟨v,t⟩⟩⟩ ⟨⟨⟨i',k'⟩,⟨u',w'⟩⟩,⟨⟨j',l'⟩,⟨v',t'⟩⟩⟩
  simp only [pull_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.prodProdProdComm_apply,interleave_entry,
    kron_entry]
  ring

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype U] [Fintype V] [Fintype W] [Fintype T]

lemma interleave_psd {D : Mat (I × J)} {E : Mat (K × L)}
    (hd : D.PosSemidef) (he : E.PosSemidef) : (interleave D E).PosSemidef :=
  pull_psd (Equiv.prodProdProdComm I K J L) (kron_psd hd he)

lemma probe_pull (e : K ≃ I) (f : L ≃ J) (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe (pull (e.prodCongr f) R) (pull e X) (pull f Y) = probe R X Y := by
  rw [probe,← pull_prod,ip_pull,probe]

lemma probe_interleave (D : Mat (I × J)) (E : Mat (K × L)) (X : Mat (I × K))
    (Y : Mat (J × L)) :
    probe (interleave D E) X Y = probe (interleave X Y) D E := by
  rw [probe,← ip_pull (Equiv.prodProdProdComm I J K L),ip_comm]
  change ip (interleave X Y) (pull _ (pull (Equiv.prodProdProdComm I K J L) (D ⊗ₖ E))) = _
  rw [pull_comp]
  rfl

omit [Fintype I] [Fintype J] in
lemma response_interleave (X : Mat (I × U)) (Y : Mat (J × V)) (A : Mat U) (B : Mat V) :
    response (interleave X Y) (A ⊗ₖ B) = response X A ⊗ₖ response Y B := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  simp only [response,of_apply,Fintype.sum_prod_type,interleave_entry,kron_entry,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u' _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun v' _ => ?_
  ring

lemma probe_contract (D : Mat (I × J)) (X : Mat (I × U)) (Y : Mat (J × V))
    (A : Mat U) (B : Mat V) :
    probe (interleave D (A ⊗ₖ B)) X Y = probe D (response X A) (response Y B) := by
  rw [probe_interleave,probe_response,response_interleave,probe]

lemma probe_contracted (X : Mat ((I × U) × (J × V))) (A : Mat U) (B : Mat V)
    (D : Mat I) (E : Mat J) :
    ip (response (pull (Equiv.prodProdProdComm I J U V) X) (A ⊗ₖ B)) (D ⊗ₖ E) =
      ip X ((D ⊗ₖ A) ⊗ₖ (E ⊗ₖ B)) := by
  rw [ip_comm,← probe_response,probe,← ip_pull (Equiv.prodProdProdComm I J U V) X,
    ← interleave_kron D E A B]
  rfl

/-- First contract the positive operator on the crossed legs using its
upper bound. The other legs then see the two partial traces separately. -/
theorem probe_crossed [DecidableEq I] [DecidableEq K]
    {D : Mat (I × J)} {E : Mat (K × L)} {A : Mat U} {B : Mat V} {C : Mat W} {F : Mat T}
    {X : Mat ((I × U) × (K × W))} {Y : Mat ((J × V) × (L × T))} {b : ℝ}
    (hd : D.PosSemidef) (he : E.PosSemidef)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef) (hf : F.PosSemidef)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hu : 0 ≤ b)
    (ht : Dom (response (pull (Equiv.prodProdProdComm I K U W) X) (A ⊗ₖ C)) (b • 1)) :
    probe (interleave (interleave D (A ⊗ₖ B)) (interleave E (C ⊗ₖ F))) X Y ≤
      b * ip Y ((ptr D ⊗ₖ B) ⊗ₖ (ptr E ⊗ₖ F)) := by
  rw [← probe_pull (Equiv.prodProdProdComm I K U W) (Equiv.prodProdProdComm J L V T),
    interleave_pair,probe_contract]
  have hz := response_psd (pull_psd (Equiv.prodProdProdComm J L V T) hy) (kron_psd hb hf)
  refine (probe_mono (interleave_psd hd he)
    (response_psd (pull_psd _ hx) (kron_psd ha hc)) hz
    (PosSemidef.one.smul hu) hz ht (Dom.refl _)).trans_eq ?_
  rw [probe,smul_kronecker,ip_smul_right,← probe,probe_one_left,interleave_ptr,
    probe_contracted]

end LogRank.TangentAlgebra

