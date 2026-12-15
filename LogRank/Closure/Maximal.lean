module
public import LogRank.Closure.Dependence

/-!
# A maximal number of essential coordinates

The bound on this maximum is uniform in the coordinate type, the number
of auxiliary variables, and all the constants in a certificate.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset

namespace LogRank.Closure

def Attained (X : Model) (k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (E : Event X I)
    (g : Label X I) (J : Finset I),
    Large E ∧ Valid E g ∧ OnCoords g J ∧ (∀ j ∈ J, Essential E g j) ∧ J.card = k

def Maximal (X : Model) (k : ℕ) : Prop := ∀ j, Attained X j → j ≤ k

lemma one_attained (X : Model) : Attained X 1 := by
  let E : Event X Unit := fun _ _ => True
  let g : Label X Unit := fun _ x => x ()
  refine ⟨Unit, inferInstance, inferInstance, E, g, univ, ?_, ?_, .univ _, ?_, by simp⟩
  · refine large_of_bound zero_lt_one (Eventually.of_forall fun i => ?_)
    simp only [E, mass, ↓reduceIte, iid, Fintype.prod_unique]
    rw [← Equiv.sum_comp (Equiv.funUnique Unit (X.A i)).symm]
    exact (X.atIndex i).law.2.ge
  · exact ⟨0, 1, le_rfl, Eventually.of_forall fun i => identity_theorem _ _ (X.atIndex i).law⟩
  · rintro ⟨⟩ _ F h ⟨c, hc, _, hmass⟩ _ hh hgh
    have hbad : ∀ᶠ _i : ℕ in U, False := by
      filter_upwards [hmass, hh, hgh, eventually_small_error (sq_pos_of_pos hc)]
        with i hm hu he hsmall
      let a := h i (fun _ => 0)
      have ha (x) (hx : F i x) : x () = a := by
        refine (he x hx).trans (hu _ _ ?_)
        intro j hj
        simp at hj
      have hl : mass (X.p i) (F i) ≤ X.p i a := by
        calc
          _ ≤ ∑ x : Unit → X.A i, if x () = a then iid (X.p i) x else 0 := by
            refine sum_le_sum fun x _ => ?_
            by_cases hx : F i x
            · simp [hx, ha x hx]
            · simp only [ite_eq_right hx]
              split
              · exact prod_nonneg fun _ _ => (X.atIndex i).law.1 _
              · exact le_rfl
          _ = X.p i a := by
            rw [← Equiv.sum_comp (Equiv.funUnique Unit (X.A i)).symm]
            simp [iid, Equiv.funUnique]
      exact ((pow_le_pow_left₀ hc.le (hm.trans hl) 2).trans ((X.atIndex i).small a)).not_gt hsmall
    exact hbad.exists.choose_spec

lemma bounded (X : Model) : ∃ D : ℕ, Maximal X D := by
  obtain ⟨D, hD⟩ := capacity_theorem X.d X.hd
  refine ⟨D, ?_⟩
  intro k hk
  by_contra! hlt
  obtain ⟨I, _, _, E, g, J, ⟨c,hc,hc',hE⟩, ⟨m,C,hC,hg⟩, _, hj, rfl⟩ := hk
  have hn : 1 ≤ Fintype.card I := by have := J.card_le_univ; omega
  obtain ⟨K₀, η, hη, hcap⟩ := hD _ m hn _ _ hC hc hc'
  have he : ∀ᶠ i in U, ∃ j : I, j ∈ J ∧ ∃ h : Input X I i → X.A i,
      Uses (univ.erase j) h ∧ η ≤ mass (X.p i) (fun x => E i x ∧ g i x = h x) := by
    filter_upwards [hE, hg, eventually_large_K X K₀] with i hm hcert hk
    let s := X.atIndex i
    exact hcap s.K hk.le _ I rfl _ _ s.law s.supp s.size s.flat _ _ _ hm hcert hlt
  obtain ⟨j, hj'⟩ := Ultrafilter.eventually_exists_iff.mp he
  have hmem : j ∈ J := hj'.exists.choose_spec.1
  obtain ⟨h, hh⟩ := late_choice (hj'.mono fun _ hi => hi.2)
  exact hj j hmem (fun i x => E i x ∧ g i x = h i x) h
    (large_of_bound hη (hh.mono fun _ hi => hi.2))
    (Eventually.of_forall fun _ _ hx => hx.1) (hh.mono fun _ hi => hi.1)
    (Eventually.of_forall fun _ _ hx => hx.2)

lemma maximize (X : Model) : ∃ k : ℕ, 0 < k ∧ Attained X k ∧ Maximal X k := by
  obtain ⟨D,hD⟩ := bounded X
  let T := (range (D+1)).filter (Attained X)
  have ht {j} (h : Attained X j) : j ∈ T :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hD _ h)), h⟩
  obtain ⟨k,hk,hmax⟩ := T.exists_max_image id ⟨_, ht (one_attained X)⟩
  exact ⟨k, hmax _ (ht (one_attained X)), (mem_filter.mp hk).2, fun _ h => hmax _ (ht h)⟩

/-- Every certified label can be predicted on a further positive event
from at most the maximal number of essential inputs. -/
lemma Maximal.extract {X : Model} {k : ℕ} (hm : Maximal X k)
    {I : Type} [Fintype I] [DecidableEq I] {E : Event X I} {g : Label X I}
    (he : Large E) (hg : Valid E g) :
    ∃ (F : Event X I) (r : Label X I) (J : Finset I),
      Large F ∧ Refines F E ∧ OnCoords r J ∧ Agrees F g r ∧ J.card ≤ k := by
  obtain ⟨F,r,J,hF,hf,hr,heq,hess⟩ := minimal he g
  exact ⟨F, r, J, hF, hf, hr, heq, hm _ ⟨I, inferInstance, inferInstance,
    F, r, J, hF, hg.transfer hf heq, hr, hess, rfl⟩⟩

end LogRank.Closure
