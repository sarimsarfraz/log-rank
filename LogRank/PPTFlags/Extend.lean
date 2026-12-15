module
public import LogRank.PPTFlags.Other

/-! The initial extension is compatible with every restriction to a subfamily. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X A I J : Type} {B S R : X → Type}
variable [Fintype A] [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]
  [∀ j, Fintype (B j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

def «initialize» (G : State (System A B S)) : State (System A (Flagged B) S) :=
  Flags.pad G (unwrap A B S) (blank S)

lemma initialize_A (G : State (System A B S)) :
    (Sites.initialize G).A = start G.A := by
  ext x y
  rw [Sites.initialize,Flags.pad_apply,start_apply,bits,bits,data,data]
  split <;> rfl

lemma initialize_symm {G : State (System A B S)} (h : Symmetric G) :
    Symmetric (Sites.initialize G) := by
  intro σ x y
  have he (x : System A (Flagged B) S) :
      bits (reorder σ x) = blank S ↔ bits x = blank S := by
    change (fun j s => (x.2 j (σ j s)).2) = blank S ↔
      (fun j s => (x.2 j s).2) = blank S
    simp only [funext_iff,blank]
    exact ⟨fun h j s => by simpa using h j ((σ j).symm s),fun h j s => h j (σ j s)⟩
  rw [initialize_A,start_apply,start_apply,he,he]
  split
  · exact h σ (data x) (data y)
  · rfl

lemma initialize_inverse (G : State (System A B S)) :
    remove (Sites.initialize G).A = G.A := by
  rw [initialize_A,remove_start]

lemma initialize_left (G : State (System A B S)) :
    (Sites.initialize G).leftMarg = G.leftMarg := by
  have h := remove_left (Sites.initialize G).A
  rw [initialize_inverse] at h
  exact State.ext h.symm

lemma initialize_score (G : State (System A B S)) (T : Mat (System A B S)) :
    Mirror.readout (lift T) (Sites.initialize G).A = Mirror.readout T G.A := by
  rw [← remove_score,initialize_inverse]

lemma initialize_one (G : State (System A B S)) (j : X) (s : S j) :
    one (Sites.initialize G) j s = Flags.initial (one G j s) := by
  apply Flags.pad_retain G (atSite A B j s) (atSite A (Flagged B) j s)
    (unwrap A B S) (Equiv.prodAssoc A (B j) Bool).symm (unzipOther B j s)
    (blank S) false ((markSite j s (blank S)).2)
  · exact fun _ => rfl
  intro x
  rw [← (markSite j s).injective.eq_iff,Prod.ext_iff]
  rfl

lemma initialize_right (G : State (System A B S)) (j : X) (s : S j) :
    Flags.remove (one (Sites.initialize G) j s).rightMarg.A = (one G j s).rightMarg.A := by
  rw [initialize_one,Flags.initial_remove_right]

variable [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

lemma initialize_marginal (G : State (System A B S)) (e : ∀ j, R j ↪ S j) :
    marginal (Sites.initialize G) e = Sites.initialize (marginal G e) := by
  apply Flags.pad_retain G (split A B e) (split A (Flagged B) e)
    (unwrap A B S) (unwrap A B R) (unzip B (Rest e))
    (blank S) (blank R) (blank (Rest e))
  · exact fun _ => rfl
  intro x
  rw [← (merge (fun _ => Bool) e).symm.injective.eq_iff,Prod.ext_iff]
  rfl

lemma initialize_marginal_score (G : State (System A B S)) (e : ∀ j, R j ↪ S j)
    (T : Mat (System A B R)) :
    Mirror.readout (lift T) (marginal (Sites.initialize G) e).A =
      Mirror.readout T (marginal G e).A := by
  rw [initialize_marginal,initialize_score]

end LogRank.PPT.Sites

