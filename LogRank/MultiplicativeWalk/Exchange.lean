module

public import LogRank.MultiplicativeWalk.Prune
public import LogRank.MultiplicativeWalk.Adaptive
public import LogRank.Fractional.Matching.Public

/-!
# One round of communication using public pruning
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Fractional
variable {V : Submodule ℝ (X → ℝ)} {S : Finset X} {T : Finset Y} {χ : I → X → Bool}
  {f : X → Y → Bool} {h n : ℕ}

def Adjust (q : X → Bool) (f : X → Y → Bool) (x : X) (y : Y) :=
  twist q (fun x' => f x' y) x

lemma adjust_protocol (q : X → Bool) (hf : Protocol f n) : Protocol (Adjust q f) (n+1) := by
  induction hf with
  | leaf b n =>
    exact Protocol.alice q (fun a _ _ => if a then b else !b) n (fun _ => .leaf _ _)
  | alice v F n _ ih => exact Protocol.alice v (fun b => Adjust q (F b)) (n+1) ih
  | bob v F n _ ih => exact Protocol.bob v (fun b => Adjust q (F b)) (n+1) ih

lemma undo (q : X → Bool) (hf : On (Adjust q f) S T n) : On f S T (n+1) := by
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨_,adjust_protocol q hg,fun x hx y hy => ?_⟩
  simp only [Adjust,twist]
  rw [he x hx y hy]
  cases hq : q x <;> simp [Adjust,twist,hq]

lemma flat_columns (hf : ∀ y ∈ T, Flat S (fun x => f x y)) : On f S T (n+1) := by
  let v (y : Y) := if hy : y ∈ T then (hf y hy).choose else false
  refine ⟨_,Protocol.bob v (fun b _ _ => b) n (fun _ => .leaf _ _),fun x hx y hy => ?_⟩
  unfold v
  rw [dite_eq_left hy]
  exact ((hf y hy).choose_spec x hx).symm

lemma lift_on (h : Protocol (fun (x : S) (y : T) => f x.val y.val) n) : On f S T n := by
  by_cases hs : S.Nonempty
  swap
  · exact ⟨_,Protocol.leaf false _,fun x hx => (hs ⟨x,hx⟩).elim⟩
  by_cases ht : T.Nonempty
  swap
  · exact ⟨_,Protocol.leaf false _,fun _ _ y hy => (ht ⟨y,hy⟩).elim⟩
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  let x' (x : X) : S := if hx : x ∈ S then ⟨x,hx⟩ else ⟨a,ha⟩
  let y' (y : Y) : T := if hy : y ∈ T then ⟨y,hy⟩ else ⟨b,hb⟩
  exact ⟨_,h.precomp x' y',fun x hx y hy => by simp [x',y',hx,hy]⟩

lemma terminal_on [Fintype X] {u : ℝ} (ht : Terminal u n)
    (hr : (finrank ℝ V:ℝ) ≤ u)
    (hf : ∀ y ∈ T, Defend χ (fun x => f x y) h S V) :
    On f S T n := by
  have hk := rank_le (S := S) (V := V) (fun (x : X) (y : T) => sign (f x y.val))
    (fun y => (hf _ y.property).start)
  exact lift_on (ht _ (le_trans (by exact_mod_cast hk) hr))

variable [Fintype I]

/-- Bob sends the flag and one bit if the answer is constant. Otherwise
he sends the name of a generator that supports adaptive continuation. -/
theorem bob_stage (hf : ∀ y ∈ T, Defend χ (fun x => f x y) (h+1) S V)
    (hc : ∀ i : I, ¬ Flat S (χ i) → ∀ T' ⊆ T,
      (∀ y ∈ T', Defend χ (fun x => f x y) h S (splitSpace V S (χ i))) →
      On f S T' n) :
    On f S T (n+1+Nat.clog 2 (Fintype.card I+1)) := by
  let P (y : Y) : Option I → Prop
    | none => Flat S (fun x => f x y)
    | some i => ¬ Flat S (χ i) ∧ Defend χ (fun x => f x y) h S
        (splitSpace V S (χ i))
  have hP (y) (hy : y ∈ T) : ∃ j, P y j := by
    rcases (hf y hy).step with h|⟨i,h⟩
    · exact ⟨none,h⟩
    exact ⟨some i,h⟩
  let a (y : Y) : Option I := if hy : y ∈ T then (hP y hy).choose else none
  have ha (j) (y) (hy : y ∈ T.filter fun y => a y = j) : P y j := by
    obtain ⟨ht,he⟩ := mem_filter.mp hy
    rw [← he]
    unfold a
    rw [dite_eq_left ht]
    exact (hP y ht).choose_spec
  rw [← Fintype.card_option]
  refine On.bob a ?_
  intro j
  cases j with
  | none => exact flat_columns (ha none)
  | some i =>
    by_cases hn : Flat S (χ i)
    · exact ⟨_,Protocol.leaf false _,fun _ _ y hy => ((ha (some i) y hy).1 hn).elim⟩
    exact (hc i hn _ (filter_subset ..) (fun y hy => (ha (some i) y hy).2)).mono (Nat.le_succ _)

/-- Alice sends either a low side containing her row, indexed by the
public order of pruning, or the survival flag. -/
theorem alice_stage (χ : I → X → Bool) (V : Submodule ℝ (X → ℝ)) (r : ℝ)
    (hl : ∀ B ⊆ S, (finrank ℝ (cut V B):ℝ) ≤ r → On f B T n)
    (hh : ∀ A ⊆ S, High χ V A r → On f A T n) :
    On f S T (n+Nat.clog 2 (Fintype.card I+1)) := by
  obtain ⟨A,ha,hA,D,hd,he,hD⟩ := prune χ V r S
  let R : Option D → Finset X
    | none => A
    | some B => B.val
  have hR (x) (hx : x ∈ S) : ∃ j, x ∈ R j := by
    rcases hD x hx with hx'|⟨B,hB,hx'⟩
    · exact ⟨none,hx'⟩
    exact ⟨some ⟨B,hB⟩,hx'⟩
  let a (x : X) : Option D := if hx : x ∈ S then (hR x hx).choose else none
  have hr (j) : (S.filter fun x => a x = j) ⊆ R j := by
    intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    rw [← he]
    unfold a
    rw [dite_eq_left hs]
    exact (hR x hs).choose_spec
  have hb : Fintype.card (Option D) ≤ Fintype.card I + 1 := by
    rw [Fintype.card_option,Fintype.card_coe]
    exact Nat.succ_le_succ (hd.trans (card_le_univ _))
  refine (On.alice a ?_).mono (Nat.add_le_add_left (Nat.clog_mono_right _ hb) _)
  intro j
  cases j with
  | none => exact (hh A ha hA).restrict (hr none) Subset.rfl
  | some B =>
    exact (hl _ (he _ B.property).1 (he _ B.property).2).restrict (hr (some B)) Subset.rfl

#print axioms bob_stage
#print axioms alice_stage

end LogRank.MultiplicativeWalk
