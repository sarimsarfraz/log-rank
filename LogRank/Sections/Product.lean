module
public import LogRank.Sections.Extension

/-!
# Closure of section bounds under finite products

The kernel of the first projection embeds in the second factor. Applying
extension closure then allows arbitrary subgroups of the product as well.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections.Small
open scoped Classical

variable {G H : Type} [Group G] [Group H] {B : ℝ}

lemma prod (hg : Small G B) (hh : Small H B) : Small (G × H) B := by
  let p := MonoidHom.fst G H
  let q := (MonoidHom.snd G H).comp p.ker.subtype
  refine extension p (hh.of_injective q ?_) hg
  intro x y h
  apply Subtype.ext
  exact Prod.ext ((MonoidHom.mem_ker.mp x.property).trans
    (MonoidHom.mem_ker.mp y.property).symm) h

lemma pi_fin (n : ℕ) (T : Fin n → Type) [∀ i, Group (T i)]
    (ht : ∀ i, Small (T i) B) : Small (∀ i, T i) B := by
  induction n with
  | zero =>
    let F : (∀ i, T i) →* Unit := 1
    exact (solvable (G := Unit) (B := B)).of_injective F
      (fun x y _ => funext fun i => Fin.elim0 i)
  | succ n ih =>
    let U := fun i : Fin n => T i.succ
    let F : (∀ i, T i) →* T 0 × (∀ i, U i) :=
      (Pi.evalMonoidHom T 0).prod (MonoidHom.pi fun i => Pi.evalMonoidHom T i.succ)
    refine ((ht 0).prod (ih U (fun i => ht i.succ))).of_injective F ?_
    intro x y h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) j

lemma pi {I : Type} [Finite I] (T : I → Type) [∀ i, Group (T i)]
    (ht : ∀ i, Small (T i) B) : Small (∀ i, T i) B := by
  let _ := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let F : (∀ i, T i) →* (∀ j, T (e j)) := MonoidHom.pi fun j => Pi.evalMonoidHom T (e j)
  refine (pi_fin _ (fun j => T (e j)) (fun j => ht (e j))).of_injective F ?_
  intro x y h
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun h j

end LogRank.Sections.Small
