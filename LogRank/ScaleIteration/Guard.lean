module

public import LogRank.ScaleIteration.Project

/-!
# Affine tests preserving weighted output labels
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

open ScaleAffine

variable {X W I J : Type} [Fintype X] [Fintype W] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {F : Collection X} {p : ℕ}
variable {V : Type} [Fintype V] (T : Tape X F.Z p)

def legal (k : ℕ) (l : F.L) (s : Role T.Labels V) : Prop :=
  k < F.level l ∨ s = .old none

omit [Fintype X] [Fintype V] [Fintype I] in
lemma legal_update {k : ℕ} {a : I → F.L} {s : I → Role T.Labels V}
    (h : ∀ i, legal T k (a i) (s i)) (i : I) (hi : (s i).active)
    (t : Role T.Labels V) : ∀ j, legal T k (a j) (update s i t j) := by
  intro j
  by_cases hji : j = i
  · subst j
    rcases h i with he|he
    · exact Or.inl he
    rw [he] at hi
    exact False.elim hi
  rw [update_of_ne hji]
  exact h j

def admissible (V : Type) (k m : ℕ)
    (A : Matrix (J → F.Z) (I → F.Z) ℝ) (s : I → Role T.Labels V) (t : J → Role T.Labels V) : Prop :=
  ∃ (a : I → F.L) (b : J → F.L), F.budget a + F.budget b ≤ m ∧
    (∀ i, legal T k (a i) (s i)) ∧ (∀ j, legal T k (b j) (t j)) ∧
    ∃ B : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ, Small B ∧ A = projected a b B

def guarded (V : Type) (k m : ℕ) : Guard T.Labels V F.Z where
  ok := admissible T V k m
  flip := by
    rintro I J _ _ _ _ A s t ⟨a,b,hm,hs,ht,B,hb,rfl⟩
    exact ⟨b,a,(Nat.add_comm _ _).trans_le hm,ht,hs,Bᵀ,hb.transpose,projected_flip a b B⟩
  update := by
    rintro I J _ _ _ _ A s t ⟨a,b,hm,hs,ht,B,hb,he⟩ i hi u
    exact ⟨a,b,hm,legal_update T hs i hi u,ht,B,hb,he⟩

lemma observed_projected (μ : Law X) (a : I → F.L) (b : J → F.L)
    (A : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ)
    (H : Fields T.Labels V X F.Z) (s : I → Role T.Labels V) (t : J → Role T.Labels V) :
    ScaleAffine.observed μ H (projected a b A) s t =
      actualTest μ A (fun i x z => H.eval (s i) x ⟨a i,z⟩)
        (fun j x z => H.eval (t j) x ⟨b j,z⟩) :=
  actual_projected μ a b A (H.eval ∘ s) (H.eval ∘ t)

omit [Fintype X] [Fintype V] in
lemma predicted_projected (a : I → F.L) (b : J → F.L)
    (A : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ)
    (P : Formal T.Labels V W F.Z) (s : I → Role T.Labels V) (t : J → Role T.Labels V) :
    ScaleAffine.predicted P (projected a b A) s t =
      formalTest A (fun i z => P.eval (s i) ⟨a i,z⟩)
        (fun j z => P.eval (t j) ⟨b j,z⟩) :=
  formal_projected a b A (P.eval ∘ s) (P.eval ∘ t)

end LogRank.ScaleIteration
