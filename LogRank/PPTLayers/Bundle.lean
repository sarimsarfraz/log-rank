module
public import LogRank.PPTSites.Main
public import LogRank.PPTInfinite.Main

/-! Bundling one position of each color into a single exchangeable layer. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A X T U : Type} {B R S : X → Type}
    [Fintype A] [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    [∀ j, Fintype (B j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]


abbrev Layer (B : X → Type) := ∀ j, B j

def reshape (A : Type) (B : X → Type) (T : Type) :
    A × (T → Layer B) ≃ System A B (fun _ => T) where
  toFun x := (x.1,fun j t => x.2 t j)
  invFun y := (y.1,fun t j => y.2 j t)
  left_inv _ := rfl
  right_inv _ := rfl

def bundle (G : State (System A B (fun _ => T))) : State (A × (T → Layer B)) :=
  G.pull (reshape A B T)

lemma Symmetric.bundle {G : State (System A B (fun _ => T))} (h : Symmetric G) :
    Site.Symmetric (bundle G) :=
  fun σ x y => h (fun _ => σ) (reshape A B _ x) (reshape A B _ y)

lemma bundle_marginal (G : State (System A B (fun _ => T))) (f : U ↪ T) :
    Site.marginal (bundle G) f = bundle (marginal G (fun _ => f)) := by
  rw [Site.marginal,bundle,State.retain_pull,bundle,marginal,State.pull_retain]
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  change (fun t : Site.Rest f => fun j => x.2 j t.val) =
    (fun t : Site.Rest f => fun j => y.2 j t.val) ↔
    (fun j => fun t : Site.Rest f => x.2 j t.val) = (fun j => fun t : Site.Rest f => y.2 j t.val)
  exact ⟨fun h => funext fun j => funext fun t => congrFun (congrFun h t) j,
    fun h => funext fun t => funext fun j => congrFun (congrFun h j) t⟩

def position (R : X → Type) (j : X) : R j ↪ Sigma R := ⟨Sigma.mk j,sigma_mk_injective⟩

abbrev Unused (B : X → Type) (j : X) := ∀ k : Site.Except j, B k.val

abbrev Extras (B R : X → Type) := ∀ p : Sigma R, Unused B p.1

def chooseLayers (A : Type) (B R : X → Type) :
    System A B R × Extras B R ≃ A × (Sigma R → Layer B) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl A).prodCongr
    ((((Equiv.piCurry (fun j (_ : R j) => B j)).symm.prodCongr (Equiv.refl _)).trans
      (zip _ _)).trans (Equiv.piCongrRight fun p : Sigma R => (Equiv.piSplitAt p.1 B).symm)))

omit [Fintype A] [Fintype X] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)] [∀ j, Fintype (B j)] in
lemma chooseLayers_symm (x : A × (Sigma R → Layer B)) :
    (chooseLayers A B R).symm x = ((x.1,fun j r => x.2 ⟨j,r⟩ j),
      fun p : Sigma R => fun k : Site.Except p.1 => x.2 p k.val) := rfl

lemma bundle_choose (G : State (System A B (fun _ => Sigma R))) :
    (bundle G).retain (chooseLayers A B R) = marginal G (position R) := by
  rw [bundle,State.retain_pull,marginal]
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  change (fun p : Sigma R => fun k : Site.Except p.1 => x.2 k.val p) =
    (fun p : Sigma R => fun k : Site.Except p.1 => y.2 k.val p) ↔
    (fun j => fun p : Site.Rest (position R j) => x.2 j p.val) =
      (fun j => fun p : Site.Rest (position R j) => y.2 j p.val)
  constructor
  · intro h
    funext j p
    have hne : j ≠ p.val.1 := by
      intro e
      apply p.property
      exact (congrArg (fun l => p.val ∈ Set.range (position R l)) e).mpr ⟨p.val.2,rfl⟩
    exact congrFun (congrFun h p.val) ⟨j,hne⟩
  · intro h
    funext p k
    have hne : p ∉ Set.range (position R k.val) := by
      rintro ⟨r,hr⟩
      exact k.property (congrArg Sigma.fst hr)
    exact congrFun (congrFun h k.val) ⟨p,hne⟩

end LogRank.PPT.Sites
