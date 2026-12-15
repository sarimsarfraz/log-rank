module
public import LogRank.Ordered.Induction

/-!
# Ordered displacements on sets with unique nonzero chords

Fix a column y. The path may be translated by an arbitrary vector
depending on both inputs, as long as it then lies in the same set
for all rows. Two distinct observed points suffice for a marker.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

variable {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}
  {S : Finset X} {T : Finset Y} {m d c k l r i j : ℕ}
open Ordered

/-- Every nonzero difference identifies the starting point of the chord. -/
def UniqueChords (V : E → Prop) : Prop :=
  ∀ a b a' b', V a → V b → V a' → V b' → b ≠ a → b-a = b'-a' → a = a'

def Translated (s : ℕ → X → Y → E) (m : ℕ) : Prop :=
  ∀ y, ∃ V, UniqueChords V ∧ ∀ x, ∃ o, ∀ i ≤ m, V (s i x y + o)

def chordTest (E : Type) : Test E := fun k z => k ≤ 2 ∧ Function.Injective z

omit [AddCommGroup E] in
lemma chord_pair (z : Fin 2 → E) : chordTest E 2 z ↔ z 0 ≠ z 1 := by
  constructor
  · exact fun h => h.2.ne (by decide)
  intro h
  refine ⟨le_rfl,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h,h.symm]

lemma chord_shift (k : ℕ) (z : Fin k → E) (a : E) :
    chordTest E k (fun i => z i - a) ↔ chordTest E k z :=
  and_congr_right' ⟨fun h _ _ he => h (congrArg (· - a) he),
    fun h _ _ he => h (sub_left_injective he)⟩

lemma pin {A B C D I J : E} {V : E → Prop} (h : UniqueChords V)
    (ha : V A) (hb : V B) (hc : V C) (hd : V D)
    (hne : B-I ≠ A-I) (h₀ : A-I = C-J) (h₁ : B-I = D-J) : I = J := by
  have hba : B ≠ A := fun e => hne (congrArg (· - I) e)
  have he : B-A = D-C := by
    rw [← sub_sub_sub_cancel_right B A I,h₀,h₁,sub_sub_sub_cancel_right]
  rw [h A B C D ha hb hc hd hba he] at h₀
  exact sub_right_injective h₀

lemma locate {V : E → Prop} (h : UniqueChords V) (hr : r ≤ m)
    (hi : Marker (chordTest E) s 2 l r i S T)
    {x x' : X} {y : Y} (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T)
    {o o' : E} (ho : ∀ t ≤ m, V (s t x y + o)) (ho' : ∀ t ≤ m, V (s t x' y + o')) :
    s i x y + o = s i x' y + o' := by
  obtain ⟨_,τ,⟨v,hv⟩,hw⟩ := hi
  have ht (a) := (mem_Icc.mp (τ a).property).2.trans hr
  have he (a) := congrFun ((hv x hx y hy).trans (hv x' hx' y hy).symm) a
  refine pin h (ho _ (ht 0)) (ho _ (ht 1)) (ho' _ (ht 0)) (ho' _ (ht 1)) ?_ ?_ ?_
  · rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    exact (hw x hx y hy).2.ne (by decide : (1 : Fin 2) ≠ 0)
  · rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    exact he 0
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact he 1

lemma chord_align (ht : Translated s m) : Alignment (chordTest E) s m d := by
  intro k hk _ l r _ hr S T _ i j hi hj
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    refine ⟨delta s i j x,fun x' hx' y hy => ?_⟩
    have he : k = 2 := le_antisymm ((hi.2.choose_spec.2 x hx y hy).1) hk
    subst k
    obtain ⟨V,hV,ho⟩ := ht y
    obtain ⟨u,hu⟩ := ho x
    obtain ⟨v,hv⟩ := ho x'
    rw [delta,delta,← add_sub_add_right_eq_sub (s j x' y) (s i x' y) v,
      locate hV hr hi hx' hx hy hv hu,locate hV hr hj hx' hx hy hv hu,
      add_sub_add_right_eq_sub]
  exact ⟨0,fun z hz => (h ⟨z,hz⟩).elim⟩

lemma chord_rules (ht : Translated s m) : Rules (chordTest E) s m d := by
  refine ⟨chord_pair,fun _ _ h => h.2,chord_shift,chord_align ht,?_⟩
  intro k hk _ l r _ _
  refine ⟨fun _ _ => 0,TwoThirds.Factors.zero.relax (Nat.zero_le _),
    fun _ _ => le_rfl,?_⟩
  intro x y
  constructor
  · rintro ⟨τ,hτ⟩
    exact (show ¬ k ≤ 2 by omega) hτ.1 |>.elim
  exact fun h => (h rfl).elim

theorem unique_chord_protocol [Fintype X] [Fintype Y] [Module ℝ E]
    (hs : VectorSteps s m c) (ht : Translated s m) (hl : l ≤ r) (hr : r ≤ m) :
    BobProtocol (delta s l r) (8192 * (Nat.clog 2 (2+m) + c)^3) := by
  have hq : Quiet (chordTest E) s 3 l r univ univ := by
    rintro _ _ _ _ ⟨τ,hτ⟩
    exact (by decide : ¬ (3:ℕ) ≤ 2) hτ.1
  have hh := (solution (chord_rules ht) hs le_rfl (k := 2) (by decide)
    l r hl hr univ univ hq).univ
  simpa [bill,size] using hh

end LogRank.Switching
