module
public import LogRank.PPTFlags.Initial
public import LogRank.PPTSites.Single

/-! Initializing the extension before any choice of a retained site. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Flags
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C S I J K : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype S] [Fintype I] [Fintype J] [Fintype K]

variable [DecidableEq S]

def unzip (S B : Type) : (S → Site B) ≃ (S → B) × (S → Bool) :=
  Equiv.arrowProdEquivProdArrow S (fun _ => B) (fun _ => Bool)

def unwrap (A S B : Type) : A × (S → Site B) ≃ (A × (S → B)) × (S → Bool) :=
  ((Equiv.refl A).prodCongr (unzip S B)).trans (Equiv.prodAssoc _ _ _).symm

def «initialize» (G : State (A × (S → B))) : State (A × (S → Site B)) :=
  pad G (unwrap A S B) (fun _ => false)

lemma initialize_apply (G : State (A × (S → B))) (x y : A × (S → Site B)) :
    (Flags.initialize G).A x y =
      if (fun i => (x.2 i).2) = (fun _ => false) ∧
         (fun i => (y.2 i).2) = (fun _ => false)
      then G.A (x.1,fun i => (x.2 i).1) (y.1,fun i => (y.2 i).1) else 0 :=
  pad_apply G (unwrap A S B) _ _ _

lemma initialize_symm {G : State (A × (S → B))} (h : PPT.Site.Symmetric G) :
    PPT.Site.Symmetric (Flags.initialize G) := by
  intro σ x y
  have he (x : A × (S → Site B)) :
      (fun i => (x.2 (σ i)).2) = (fun _ => false) ↔
      (fun i => (x.2 i).2) = (fun _ => false) := by
    simp only [funext_iff]
    exact ⟨fun h i => by simpa using h (σ.symm i),fun h i => h (σ i)⟩
  rw [initialize_apply,initialize_apply]
  simp only [PPT.Site.reorder,Function.comp_apply,he]
  split
  · exact h σ (x.1,fun i => (x.2 i).1) (y.1,fun i => (y.2 i).1)
  · rfl

lemma initialize_one (G : State (A × (S → B))) (i : S) :
    PPT.Site.one (Flags.initialize G) i = initial (PPT.Site.one G i) := by
  apply pad_retain G (PPT.Site.atSite A B i) (PPT.Site.atSite A (Site B) i)
    (unwrap A S B) (Equiv.prodAssoc A B Bool).symm
    (unzip (PPT.Site.Except i) B) (fun _ => false) false (fun _ => false)
  · exact fun _ => rfl
  · intro x
    change (fun j => (x.2 j).2) = (fun _ => false) ↔
      (x.2 i).2 = false ∧ (fun j : PPT.Site.Except i => (x.2 j.val).2) = (fun _ => false)
    simp only [funext_iff]
    refine ⟨fun h => ⟨h i,fun j => h j.val⟩,?_⟩
    rintro ⟨hi,h⟩ j
    by_cases he : j = i
    · exact he.symm ▸ hi
    · exact h ⟨j,he⟩

lemma initialize_left (G : State (A × (S → B))) :
    (Flags.initialize G).leftMarg = G.leftMarg := by
  apply State.ext
  ext x y
  rw [State.leftMarg_apply,State.leftMarg_apply,
    ← (unzip S B).symm.sum_comp (fun z => (Flags.initialize G).A (x,z) (y,z)),Fintype.sum_prod_type]
  simp only [Flags.initialize,pad_apply]
  change (∑ c : S → B, ∑ z : S → Bool,
    if z = (fun _ => false) ∧ z = (fun _ => false) then G.A (x,c) (y,c) else 0) = _
  simp

lemma initialize_score (G : State (A × (S → B))) (T : Mat (A × B)) (i : S) :
    Mirror.readout (lift T) (PPT.Site.one (Flags.initialize G) i).A =
      Mirror.readout T (PPT.Site.one G i).A := by
  rw [initialize_one,initial_score]

lemma initialize_right (G : State (A × (S → B))) (i : S) :
    remove (PPT.Site.one (Flags.initialize G) i).rightMarg.A = (PPT.Site.one G i).rightMarg.A := by
  rw [initialize_one,initial_remove_right]




lemma initialize_marginal {R : Type} [Fintype R] [DecidableEq R]
    (G : State (A × (S → B))) (e : R ↪ S) :
    PPT.Site.marginal (Flags.initialize G) e = Flags.initialize (PPT.Site.marginal G e) := by
  apply pad_retain G (PPT.Site.split A B e) (PPT.Site.split A (Site B) e)
    (unwrap A S B) (unwrap A R B) (unzip (PPT.Site.Rest e) B)
    (fun _ => false) (fun _ => false) (fun _ => false)
  · exact fun _ => rfl
  · intro x
    change (fun j => (x.2 j).2) = (fun _ => false) ↔
      (fun j => (x.2 (e j)).2) = (fun _ => false) ∧
      (fun j : PPT.Site.Rest e => (x.2 j.val).2) = (fun _ => false)
    simp only [funext_iff]
    refine ⟨fun h => ⟨fun j => h (e j),fun j => h j.val⟩,?_⟩
    rintro ⟨hi,h⟩ j
    by_cases he : j ∈ Set.range e
    · obtain ⟨r,rfl⟩ := he
      exact hi r
    · exact h ⟨j,he⟩

end LogRank.PPT.Flags
