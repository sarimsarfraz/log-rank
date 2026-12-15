module
public import LogRank.MixedAnd.Gates.Restriction

/-!
# Decision trees from one-sided sensitivity

When a restriction is nonconstant, it contains completions of both
colors. A budget of disjoint sensitive blocks on either one color
therefore suffices to bound the number of rounds.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open Finset PrivateDegree
open scoped Classical

variable {I : Type} {f : Cube I → Bool} {n m : ℕ}

lemma Query.mono (h : Query f n) (hm : n ≤ m) : Query f m := by
  induction h generalizing m with
  | leaf v n => exact .leaf _ _
  | ask i F n _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .ask i F _ (fun v => ih v (by omega))

variable [Fintype I] [DecidableEq I] {z x y : Cube I} {S R : Finset I}
  {b d : ℕ} {v : Bool}

def QueryOn (f : Cube I → Bool) (z : Cube I) (R : Finset I) (n : ℕ) :=
  ∃ g, Query g n ∧ ∀ x, change z x ⊆ R → g x = f x

omit [DecidableEq I] in
lemma QueryOn.mono (h : QueryOn f z R n) (hm : n ≤ m) : QueryOn f z R m := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg.mono hm,he⟩

omit [DecidableEq I] in
private lemma within (hx : change z x ⊆ R) (hy : change x y ⊆ R) : change z y ⊆ R := by
  intro i hi
  by_cases he : z i = x i
  · exact hy (mem_change.mpr fun h => mem_change.mp hi (he.trans h))
  exact hx (mem_change.mpr he)

lemma batch (hs : S ⊆ R)
    (h : ∀ z', change z z' ⊆ R → QueryOn f z' (R \ S) n) :
    QueryOn f z R (n + S.card) := by
  induction S using Finset.induction_on generalizing z R with
  | empty => simpa using h z (by simp [change])
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,← Nat.add_assoc]
    have hr : i ∈ R := hs (mem_insert_self ..)
    have hs' : S ⊆ R.erase i :=
      fun j hj => mem_erase.mpr ⟨fun he => hi (he ▸ hj),hs (mem_insert_of_mem hj)⟩
    have he : R.erase i \ S = R \ insert i S := by
      ext j
      simp only [mem_sdiff,mem_erase,mem_insert]
      tauto
    have hp (t : Bool) : QueryOn f (Function.update z i t) (R.erase i) (n + S.card) := by
      refine ih hs' (fun z' hz' => ?_)
      rw [he]
      refine h z' (within ?_ (hz'.trans (erase_subset ..)))
      intro j hj
      by_cases hji : j = i
      · exact hji.symm ▸ hr
      simp [hji] at hj
    choose g hg he' using hp
    refine ⟨_,.ask i g _ hg,fun x hx => he' _ _ ?_⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      simp at hj
    exact mem_erase.mpr ⟨hji,hx (by simpa [hji] using hj)⟩

theorem query_on (hd : HasDegree f d)
    (hb : ∀ x, change z x ⊆ R → f x = v → Budget f x R (b+1)) :
    QueryOn f z R (b*d) := by
  induction b generalizing z R with
  | zero =>
    refine ⟨_,.leaf (f z) _,fun x hx => ?_⟩
    by_contra hn
    have hz : change z z ⊆ R := by simp [change]
    obtain ⟨S,hs,_,hp⟩ := pivot_on hd ⟨x,hx,Ne.symm hn⟩
    have he : f z = v ∨ f x = v := by
      change f z ≠ f x at hn
      cases hz' : f z <;> cases hx' : f x <;> cases v <;> simp [hz',hx'] at hn ⊢
    rcases he with he | he
    · exact (Nat.lt_irrefl 0) (shrink_budget (hb z hz he) hs (hp z hz)).positive
    exact (Nat.lt_irrefl 0) (shrink_budget (hb x hx he) hs (hp x hx)).positive
  | succ b ih =>
    by_cases hn : ∃ x, change z x ⊆ R ∧ f x ≠ f z
    · obtain ⟨S,hs,hS,hp⟩ := pivot_on hd hn
      rw [Nat.succ_mul]
      refine (batch (n := b*d) hs ?_).mono (Nat.add_le_add_left hS _)
      intro z' hz'
      refine ih fun x hx he => ?_
      have hx' := within hz' (hx.trans sdiff_subset)
      exact shrink_budget (hb x hx' he) hs (hp x hx')
    exact ⟨_,.leaf (f z) _,fun x hx => by_contra fun he => hn ⟨x,hx,Ne.symm he⟩⟩

omit [DecidableEq I] in
theorem query_one_side (hd : HasDegree f d)
    (hb : ∀ x, f x = v → Budget f x univ (b+1)) : Query f (b*d) := by
  obtain ⟨g,hg,he⟩ := query_on (z := fun _ => false) hd (fun x _ => hb x)
  have heq : g = f := funext fun x => he x (subset_univ _)
  exact heq ▸ hg

omit [DecidableEq I] in
theorem query_of_degree (hd : HasDegree f d) (hb : BS f b) : Query f (b*d) :=
  query_one_side (v := true) hd (fun x _ B hB => Nat.lt_succ_of_le (hb x B hB))

theorem Bound.query (h : Bound f v b) (hd : HasDegree f d) : Query f (b*d) :=
  query_one_side hd (fun _ hx => h.budget hx)

end LogRank.Gates
