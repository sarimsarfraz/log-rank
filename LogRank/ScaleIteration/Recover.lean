module

public import LogRank.ScaleIteration.Extend

/-!
# Removing the newest recorded chart by Gaussian replacement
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
variable (T : Tape X F.Z p) (C : Chart X F.Z p)

def restore : T.Tag → Role T.Labels C.H
  | none => .F
  | some t => .old t

omit [Fintype X] in
lemma restore_valid (t : T.Tag) : (restore T C t).valid := by cases t <;> trivial

omit [Fintype X] in
lemma restore_excludes (t : T.Tag) : restore T C t ≠ .G := by cases t <;> simp [restore]

omit [Fintype X] in
lemma restore_legal {k : ℕ} {l : F.L} {t : T.Tag} (h : T.permitted k l t) :
    legal T k l (restore T C t) := by
  rcases h with h|rfl
  · exact Or.inl h
  exact Or.inr rfl

omit [Fintype X] in
lemma restore_real (f g r : X → F.Z → ℝ) (t : T.Tag) :
    (data T C f g r).eval (restore T C t) = T.apply f r t := by cases t <;> rfl

def liftMap {V Z : Type} (U : Type) (L : (V → ℝ) →ₗ[ℝ] (Z → MvPolynomial W ℝ)) :
    (V → ℝ) →ₗ[ℝ] (Z → MvPolynomial (W ⊕ U) ℝ) where
  toFun y z := rename Sum.inl (L y z)
  map_add' x y := by ext z : 1; simp
  map_smul' r x := by ext z : 1; simp [MvPolynomial.smul_eq_C_mul]

variable {Γ : Mat C.H} (hp : Γ.PosSemidef) (b : ℝ)

/-- The active field gets new coordinates. All older fields are embedded
independently of those coordinates. -/
def recover (P : (extend T C).Form W) : T.Form (W ⊕ C.H) where
  active := (gaussian (prior T C P) hp b).F
  retained z := rename Sum.inl (P.retained z)
  maps i := liftMap C.H (P.maps (some i))

omit [Fintype X] [Fintype W] in
lemma restore_formal (P : (extend T C).Form W) (t : T.Tag) :
    (gaussian (prior T C P) hp b).eval (restore T C t) =
      (recover T C hp b P).eval t := by
  rcases t with _|(_|⟨i,y⟩) <;> rfl

lemma recover_compare {μ : Law X} {k m n : ℕ} {D R δ : ℝ} {f g r : X → F.Z → ℝ}
    {P : (extend T C).Form W} (hF : F.Valid μ R n D)
    (h : comparison (guarded T C.H k m) μ (data T C f g r)
      (gaussian (prior T C P) hp b) m .G δ) :
    T.Compare μ f r (recover T C hp b P) k m δ := by
  intro I J _ _ _ _ a u hm s t hs ht A hA
  have hd := (Nat.add_le_add (card_budget hF a) (card_budget hF u)).trans hm
  have hl : (guarded T C.H k m).ok (projected a u A)
      (restore T C ∘ s) (restore T C ∘ t) :=
    ⟨a,u,hm,fun i => restore_legal T C (hs i),fun j => restore_legal T C (ht j),A,hA,rfl⟩
  have he := h hd (restore T C ∘ s) (restore T C ∘ t)
    (fun i => restore_valid T C (s i)) (fun j => restore_valid T C (t j))
    (fun i => restore_excludes T C (s i)) (fun j => restore_excludes T C (t j))
    _ (projected_small _ _ hA) hl
  rw [observed_projected T,predicted_projected T] at he
  simp only [Function.comp_apply,restore_real,restore_formal] at he
  exact he

end LogRank.ScaleIteration
