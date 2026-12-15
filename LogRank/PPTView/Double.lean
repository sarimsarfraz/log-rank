module
public import LogRank.PPTView.Site

/-! Discard the second spectator register and permute the sites of the second copy. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

variable [DecidableEq S]

open Site

def joinCopies (A B S : Type) (σ : Equiv.Perm B) :
    (A × (S ⊕ S → B)) × A ≃ (A × (S → B)) × (A × (S → B)) where
  toFun p := ((p.1.1,fun i => p.1.2 (.inl i)),(p.2,fun i => σ.symm (p.1.2 (.inr i))))
  invFun p := ((p.1.1,Sum.elim p.1.2 (σ ∘ p.2.2)),p.2.1)
  left_inv p := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    cases i <;> simp
  right_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    simp

variable (σ : Equiv.Perm B) (P : State ((A × (S → B)) × (A × (S → B))))

def double := P.retain (joinCopies A B S σ)

omit [Fintype A] [Fintype B] [Fintype S] [DecidableEq S] in
lemma agree_left (i : S) (x y : (A × (S → B)) × (A × (S → B))) :
    ((fun j : Site.Except (Sum.inl i : S ⊕ S) =>
      Sum.elim x.1.2 (σ ∘ x.2.2) j.val) = (fun j => Sum.elim y.1.2 (σ ∘ y.2.2) j.val) ∧
      x.2.1 = y.2.1) ↔
      (fun j : Site.Except i => x.1.2 j.val) = (fun j => y.1.2 j.val) ∧ x.2 = y.2 := by
  constructor
  · rintro ⟨h,ha⟩
    refine ⟨funext fun j => congrFun h ⟨.inl j.val,fun he => j.property (Sum.inl.inj he)⟩,
      Prod.ext ha (funext fun j => σ.injective ?_)⟩
    exact congrFun h ⟨.inr j,by simp⟩
  · rintro ⟨h,he⟩
    refine ⟨funext fun j => ?_,congrArg Prod.fst he⟩
    rcases j with ⟨j,hj⟩
    cases j with
    | inl j => exact congrFun h ⟨j,fun hh => hj (congrArg _ hh)⟩
    | inr j => simp [he]

lemma double_left (i : S) :
    one (double σ P) (Sum.inl i) = one P.leftMarg i := by
  have h : P.leftMarg = P.retain (Equiv.refl _) := rfl
  rw [h,Site.one,Site.one,double,State.retain_retain,State.retain_retain]
  apply P.retain_congr
  · exact fun _ => rfl
  intro x y
  exact (Prod.mk.injEq ..).to_iff.trans ((agree_left σ i x y).trans (Prod.mk.injEq ..).to_iff.symm)

omit [Fintype A] [Fintype B] [Fintype S] [DecidableEq S] in
lemma agree_right (i : S) (x y : (A × (S → B)) × (A × (S → B))) :
    ((fun j : Site.Except (Sum.inr i : S ⊕ S) =>
      Sum.elim x.1.2 (σ ∘ x.2.2) j.val) = (fun j => Sum.elim y.1.2 (σ ∘ y.2.2) j.val) ∧
      x.2.1 = y.2.1) ↔
      (x.1.2 i,fun j : Site.Except i => x.1.2 j.val) = (y.1.2 i,fun j => y.1.2 j.val) ∧
      (x.2.1,fun j : Site.Except i => x.2.2 j.val) = (y.2.1,fun j => y.2.2 j.val) := by
  constructor
  · rintro ⟨h,ha⟩
    have he (j : S) : x.1.2 j = y.1.2 j := congrFun h ⟨.inl j,by simp⟩
    refine ⟨Prod.ext (he i) (funext fun j => he j.val),Prod.ext ha (funext fun j => σ.injective ?_)⟩
    exact congrFun h ⟨.inr j.val,fun hh => j.property (Sum.inr.inj hh)⟩
  · rintro ⟨h,he⟩
    obtain ⟨hh,ht⟩ := Prod.mk.inj h
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    refine ⟨funext fun j => ?_,ha⟩
    rcases j with ⟨j,hj⟩
    cases j with
    | inl j =>
      by_cases hi : j = i
      · exact hi.symm ▸ hh
      · exact congrFun ht ⟨j,hi⟩
    | inr j => exact congrArg σ (congrFun hb ⟨j,fun hh => hj (congrArg _ hh)⟩)

lemma double_right (i : S) :
    one (double σ P) (Sum.inr i) =
      (P.retain (crossed (atSite A B i))).pull ((Equiv.refl A).prodCongr σ.symm) := by
  rw [Site.one,double,State.retain_retain,State.pull_retain]
  apply P.retain_congr
  · exact fun _ => rfl
  intro x y
  exact (Prod.mk.injEq ..).to_iff.trans
    ((agree_right σ i x y).trans (Prod.mk.injEq ..).to_iff.symm)

end LogRank.PPT.Mirror
