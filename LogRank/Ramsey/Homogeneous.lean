module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Powerset

/-! A simultaneous finite Ramsey theorem. A finite coloring of all subsets
of a sufficiently large set is constant on each level of the power set
of some prescribed-size subset. We give the compactness argument directly. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Filter

namespace LogRank.Ramsey

variable {C : Type} [Finite C]

/-- Reuse one ultrafilter refining the tails of the natural numbers. -/
private def tails : Ultrafilter ℕ := Ultrafilter.of atTop

private lemma later (a : ℕ) : ∀ᶠ x in tails, a < x :=
  (eventually_gt_atTop a).filter_mono (Ultrafilter.of_le atTop)

private lemma constant_color (f : ℕ → C) : ∃ c, ∀ᶠ x in tails, f x = c := by
  apply Ultrafilter.eventually_exists_iff.mp
  exact Eventually.of_forall fun x => ⟨f x, rfl⟩

/-- Stabilized color after adjoining `j` fresh points successively. -/
private def extension (c : Finset ℕ → C) : ℕ → Finset ℕ → C
  | 0 => c
  | j + 1 => fun s => (constant_color (fun x => extension c j (insert x s))).choose

private lemma stabilize (c : Finset ℕ → C) (j : ℕ) (s : Finset ℕ) :
    ∀ᶠ x in tails, extension c j (insert x s) = extension c (j + 1) s :=
  (constant_color (fun x => extension c j (insert x s))).choose_spec

private lemma extend_all (c : Finset ℕ → C) (n : ℕ) :
    ∀ m : ℕ, m ≤ n → ∃ T : Finset ℕ, T.card = m ∧
      ∀ s ⊆ T, ∀ j : ℕ, j + s.card ≤ n →
        extension c j s = extension c (j + s.card) ∅ := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨∅, rfl, ?_⟩
    intro s hs j _
    simp [subset_empty.mp hs]
  | succ m ih =>
    intro hm
    obtain ⟨T, hT, hsub⟩ := ih (by omega)
    have hb : ∀ᶠ x in tails, ∀ a ∈ T, a < x :=
      T.eventually_all.mpr fun a _ => later a
    have he : ∀ᶠ x in tails, ∀ s ∈ T.powerset, ∀ j ∈ range (n + 1),
        extension c j (insert x s) = extension c (j + 1) s :=
      T.powerset.eventually_all.mpr fun s _ =>
        (range (n + 1)).eventually_all.mpr fun j _ => stabilize c j s
    obtain ⟨x, hx, hx'⟩ := (hb.and he).exists
    have hnx : x ∉ T := fun h => lt_irrefl x (hx x h)
    refine ⟨insert x T, by rw [card_insert_of_notMem hnx, hT], ?_⟩
    intro s hs j hj
    by_cases hxs : x ∈ s
    · have heT : s.erase x ⊆ T := by
        intro a ha
        exact (mem_insert.mp (hs (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
      have hcard := card_erase_add_one hxs
      have ha := hx' _ (mem_powerset.mpr heT) j (mem_range.mpr (by omega))
      rw [insert_erase hxs, hsub _ heT (j + 1) (by omega),
        show j + 1 + (s.erase x).card = j + s.card by omega] at ha
      exact ha
    · exact hsub s (fun a ha => (mem_insert.mp (hs ha)).resolve_left
        (fun h => hxs (h ▸ ha))) j hj

/-- Homogeneity of all subset sizes on a finite set. -/
def Homogeneous {X : Type} (c : Finset X → C) (T : Finset X) : Prop :=
  ∀ s ⊆ T, ∀ t ⊆ T, s.card = t.card → c s = c t

private lemma homogeneous_nat (n : ℕ) (c : Finset ℕ → C) :
    ∃ T : Finset ℕ, T.card = n ∧ Homogeneous c T := by
  obtain ⟨T, hT, hs⟩ := extend_all c n n le_rfl
  refine ⟨T, hT, ?_⟩
  intro s hs' t ht hst
  have he (a : Finset ℕ) (ha : a ⊆ T) : c a = extension c a.card ∅ := by
    have h := hs a ha 0 (by simpa [← hT] using card_le_card ha)
    simpa only [Nat.zero_add, extension] using h
  rw [he s hs', he t ht, hst]

/-- Simultaneous finite Ramsey theorem, with the color type fixed before
choosing the number of points. -/
theorem finite_ramsey (C : Type) [Finite C] (n : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ c : Finset (Fin N) → C,
      ∃ T : Finset (Fin N), T.card = n ∧ Homogeneous c T := by
  by_contra h
  have bad (N : ℕ) : ∃ c : Finset (Fin (N+1)) → C,
      ¬ ∃ T, T.card = n ∧ Homogeneous c T := by
    by_contra! hn
    exact h ⟨N+1, Nat.succ_pos N, hn⟩
  choose color hcolor using bad
  let emb := fun N (a : ℕ) => if ha : a < N + 1 then (⟨a, ha⟩ : Fin (N+1)) else 0
  let lift := fun (N : ℕ) (s : Finset ℕ) => color N (s.image (emb N))
  let c := fun s => (constant_color fun N => lift N s).choose
  obtain ⟨T, hT, hh⟩ := homogeneous_nat n c
  have hb : ∀ᶠ N in tails, ∀ a ∈ T, a < N :=
    T.eventually_all.mpr fun a _ => later a
  have he : ∀ᶠ N in tails, ∀ s ∈ T.powerset, lift N s = c s :=
    T.powerset.eventually_all.mpr fun s _ =>
      (constant_color fun N => lift N s).choose_spec
  obtain ⟨N, hN, hstable⟩ := (hb.and he).exists
  have hinj : Set.InjOn (emb N) (T : Set ℕ) := by
    intro a ha b hb' hab
    have ha' : a < N+1 := Nat.lt_succ_of_lt (hN _ ha)
    have hb'' : b < N+1 := Nat.lt_succ_of_lt (hN _ hb')
    simpa [emb, ha', hb''] using hab
  apply hcolor N
  refine ⟨T.image (emb N), (card_image_of_injOn hinj).trans hT, ?_⟩
  intro s hs t ht hst
  obtain ⟨a, ha, rfl⟩ := subset_image_iff.mp hs
  obtain ⟨b, hb', rfl⟩ := subset_image_iff.mp ht
  rw [card_image_of_injOn (hinj.mono ha), card_image_of_injOn (hinj.mono hb')] at hst
  exact (hstable a (mem_powerset.mpr ha)).trans ((hh a ha b hb' hst).trans
    (hstable b (mem_powerset.mpr hb')).symm)

end LogRank.Ramsey
