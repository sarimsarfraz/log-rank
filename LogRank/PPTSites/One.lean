module
public import LogRank.PPTSites.Rest

/-! Keeping a distinguished site or discarding just that site. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Site

variable {R S : Type} [DecidableEq S] [DecidableEq R]

abbrev Except (i : S) := {j : S // j ≠ i}

def skip (i : S) : Except i ↪ S := ⟨Subtype.val,Subtype.val_injective⟩

def atSite (A B : Type) (i : S) : (A × B) × (Except i → B) ≃ A × (S → B) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl A).prodCongr (Equiv.funSplitAt i B).symm)

def omitSite (A B : Type) (i : S) : (A × (Except i → B)) × B ≃ A × (S → B) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl A).prodCongr
    ((Equiv.prodComm _ _).trans (Equiv.funSplitAt i B).symm))

omit [Fintype A] [Fintype B] in
lemma atSite_symm (i : S) (x : A × (S → B)) :
    (atSite A B i).symm x = ((x.1,x.2 i),fun s => x.2 s.val) := rfl

omit [Fintype A] [Fintype B] in
lemma omitSite_symm (i : S) (x : A × (S → B)) :
    (omitSite A B i).symm x = ((x.1,fun s => x.2 s.val),x.2 i) := rfl

variable [Fintype S] [Fintype R] (G : State (A × (S → B)))

def one (G : State (A × (S → B))) (i : S) := G.retain (atSite A B i)

def drop (G : State (A × (S → B))) (i : S) := G.retain (omitSite A B i)

lemma drop_eq (i : S) : drop G i = marginal G (skip i) := by
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  change x.2 i = y.2 i ↔ (fun s : Rest (skip i) => x.2 s.val) = (fun s => y.2 s.val)
  rw [away_iff]
  constructor
  · intro h s hs
    by_cases hi : s = i
    · exact hi.symm ▸ h
    · exact (hs ⟨⟨s,hi⟩,rfl⟩).elim
  · intro h
    apply h
    rintro ⟨s,he⟩
    exact s.property he

lemma one_left (i : S) : (one G i).leftMarg = G.leftMarg := by
  apply State.ext
  ext a b
  simp only [State.leftMarg_apply,one,State.retain_apply]
  rw [← Equiv.sum_comp (Equiv.funSplitAt i B).symm (fun v => G.A (a,v) (b,v)),
    Fintype.sum_prod_type]
  rfl

lemma one_marginal (e : R ↪ S) (i : R) : one (marginal G e) i = one G (e i) := by
  rw [one,marginal,State.retain_retain,one]
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  change ((fun r : Except i => x.2 (e r.val)),fun s : Rest e => x.2 s.val) =
    ((fun r : Except i => y.2 (e r.val)),fun s : Rest e => y.2 s.val) ↔
    (fun s : Except (e i) => x.2 s.val) = (fun s => y.2 s.val)
  rw [Prod.mk.injEq,away_iff]
  constructor
  · rintro ⟨hr,hs⟩
    funext s
    by_cases he : s.val ∈ Set.range e
    · obtain ⟨r,h⟩ := he
      rw [← h]
      exact congrFun hr ⟨r,fun e' => s.property (h.symm.trans (congrArg _ e'))⟩
    · exact hs _ he
  · intro h
    exact ⟨funext fun r => congrFun h ⟨_,fun e' => r.property (e.injective e')⟩,
      fun s hs => congrFun h ⟨s,fun he => hs ⟨i,he.symm⟩⟩⟩

end Site
end LogRank.PPT
