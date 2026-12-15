module

public import LogRank.ScaleIteration.Guard

/-!
# Adding one recorded chart to the tape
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

def extend : Tape X F.Z p where
  D := Option T.D
  fd := inferInstance
  entry
    | none => C
    | some i => T.entry i

omit [Fintype X] in
lemma extend_card : Fintype.card (extend T C).D = Fintype.card T.D + 1 :=
  Fintype.card_option

/-- Interpret a base-field role using the extended tape. -/
def forward : ∀ t : Role T.Labels C.H, t.valid → (extend T C).Tag
  | .F, _ => none
  | .G, _ => none
  | .fixed y, hy => some (some ⟨none,y,hy⟩)
  | .old none, _ => some none
  | .old (some ⟨i,y⟩), _ => some (some ⟨some i,y⟩)

def data (f g r : X → F.Z → ℝ) : Fields T.Labels C.H X F.Z :=
  ⟨f,g,C.map,T.recorded r⟩

/-- The recursive answer supplies formal polynomials for the base field,
the newly recorded map, the retained stack and all earlier records. -/
def prior (P : (extend T C).Form W) : Formal T.Labels C.H W F.Z where
  F := 0
  G := P.active
  L := P.maps none
  d
    | none => P.retained
    | some ⟨i,y⟩ => P.maps (some i) y.val

omit [Fintype X] in
lemma forward_permitted {k : ℕ} {l : F.L} {t : Role T.Labels C.H} (ht : t.valid)
    (h : legal T k l t) : (extend T C).permitted k l (forward T C t ht) := by
  rcases h with h|rfl
  · exact Or.inl h
  exact Or.inr rfl

omit [Fintype X] in
lemma forward_real (f g r : X → F.Z → ℝ) {s : Role T.Labels C.H} (hs : s.valid)
    (h : s ≠ .F) :
    (data T C f g r).eval s = (extend T C).apply g r (forward T C s hs) := by
  rcases s with _|_|y|(_|⟨i,y⟩)
  · exact False.elim (h rfl)
  all_goals rfl

omit [Fintype X] [Fintype W] in
lemma forward_formal (P : (extend T C).Form W) {s : Role T.Labels C.H} (hs : s.valid)
    (h : s ≠ .F) :
    (prior T C P).eval s = P.eval (forward T C s hs) := by
  rcases s with _|_|y|(_|⟨i,y⟩)
  · exact False.elim (h rfl)
  all_goals rfl

lemma forward_compare {μ : Law X} {k m : ℕ} {δ : ℝ} {f g r : X → F.Z → ℝ}
    {P : (extend T C).Form W} (h : (extend T C).Compare μ g r P k m δ) :
    comparison (guarded T C.H k m) μ (data T C f g r) (prior T C P) m .F δ := by
  intro I J _ _ _ _ _ s t hs ht hs' ht' A _ hok
  obtain ⟨a,b,hm,h₁,h₂,B,hb,rfl⟩ := hok
  rw [observed_projected T,predicted_projected T]
  have h₃ (i : I) := forward_real T C f g r (hs i) (hs' i)
  have h₄ (j : J) := forward_real T C f g r (ht j) (ht' j)
  have h₅ (i : I) := forward_formal T C P (hs i) (hs' i)
  have h₆ (j : J) := forward_formal T C P (ht j) (ht' j)
  simp only [h₃,h₄,h₅,h₆]
  exact h a b hm (fun i => forward T C (s i) (hs i)) (fun j => forward T C (t j) (ht j))
    (fun i => forward_permitted T C (hs i) (h₁ i)) (fun j => forward_permitted T C (ht j) (h₂ j))
    B hb

end LogRank.ScaleIteration
