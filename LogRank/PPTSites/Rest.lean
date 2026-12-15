module
public import LogRank.PPTSites.Site
public import LogRank.PPTSites.Join

/-! Agreement away from the retained positions, including nested restrictions. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace State

lemma retain_all (G : State A) {e : A × B ≃ A}
    (h : ∀ x, (e.symm x).1 = x) (hr : ∀ x y, (e.symm x).2 = (e.symm y).2) :
    G.retain e = G := by
  let f : A × Unit ≃ A := Equiv.prodUnique A Unit
  have hf : G.retain f = G := by
    apply State.ext
    ext i j
    rw [retain_apply,Fintype.sum_unique]
    rfl
  exact (G.retain_congr (f := f) h
    (fun x y => iff_of_true (hr x y) (Subsingleton.elim _ _))).trans hf

end State

namespace Site

variable {R S U : Type}

def Away (e : R ↪ S) (x y : S → B) := ∀ s, s ∉ Set.range e → x s = y s

omit [Fintype B]

lemma away_iff (e : R ↪ S) (x y : S → B) :
    (fun s : Rest e => x s.val) = (fun s : Rest e => y s.val) ↔ Away e x y :=
  ⟨fun h s hs => congrFun h ⟨s,hs⟩,fun h => funext fun s => h _ s.property⟩

lemma away_refl (x y : S → B) : Away (Function.Embedding.refl S) x y :=
  fun s h => (h ⟨s,rfl⟩).elim

lemma away_trans (e : R ↪ S) (f : U ↪ R) (x y : S → B) :
    Away f (x ∘ e) (y ∘ e) ∧ Away e x y ↔ Away (f.trans e) x y := by
  constructor
  · rintro ⟨hr,hs⟩ s h
    by_cases he : s ∈ Set.range e
    · obtain ⟨r,rfl⟩ := he
      apply hr r
      rintro ⟨u,rfl⟩
      exact h ⟨u,rfl⟩
    · exact hs s he
  · intro h
    constructor
    · intro r hr
      apply h (e r)
      rintro ⟨u,hu⟩
      exact hr ⟨u,e.injective hu⟩
    · intro s hs
      apply h s
      rintro ⟨u,hu⟩
      exact hs ⟨f u,hu⟩

lemma away_post {e f : R ↪ S} (σ : Equiv.Perm S) (h : ∀ r, σ (e r) = f r) (x y : S → B) :
    Away e (x ∘ σ) (y ∘ σ) ↔ Away f x y := by
  constructor
  · intro he s hs
    obtain ⟨s,rfl⟩ := σ.surjective s
    apply he s
    rintro ⟨r,rfl⟩
    exact hs ⟨r,(h r).symm⟩
  · intro hf s hs
    apply hf (σ s)
    rintro ⟨r,hr⟩
    exact hs ⟨r,σ.injective ((h r).trans hr)⟩

lemma away_pre (e : R ↪ S) (σ : Equiv.Perm R) (x y : S → B) :
    Away e x y ↔ Away (σ.toEmbedding.trans e) x y := by
  have h : Set.range (σ.toEmbedding.trans e) = Set.range e := by
    ext s
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨σ r,rfl⟩
    · rintro ⟨r,rfl⟩
      obtain ⟨r,rfl⟩ := σ.surjective r
      exact ⟨r,rfl⟩
  simp only [Away,h]

end Site

end LogRank.PPT
