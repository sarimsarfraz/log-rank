module

public import LogRank.Trace.Stage

/-!
# Encoding row or column trace labels and iterating rank reduction
-/

@[expose] public section
noncomputable section
namespace LogRank.Trace
open Finset Ordered
open scoped Classical

variable {X Y : Type}

open Module

variable {S : Finset X} {T : Finset Y} {f : X → Y → ℝ} {V : Submodule ℝ (X → ℝ)}
  {k n l d b : ℕ}

theorem Cover.select {P : Finset X → Prop} (h : Cover S k P) (hn : S.Nonempty) :
    ∃ D : Finset (Finset X), Nonempty D ∧ D.card ≤ k ∧
      ∃ i : X → D, ∀ j : D, P j.val ∧ (S.filter fun x => i x = j) ⊆ j.val := by
  obtain ⟨D,hc,hP,he⟩ := h
  obtain ⟨x₀,h₀⟩ := hn
  obtain ⟨R,hR,_⟩ := he x₀ h₀
  let i (x : X) : D := if hx : x ∈ S then
    ⟨(he x hx).choose,(he x hx).choose_spec.1⟩ else ⟨R,hR⟩
  refine ⟨D,⟨⟨R,hR⟩⟩,hc,i,fun j => ⟨hP _ j.property,?_⟩⟩
  intro x ht
  obtain ⟨hx,rfl⟩ := mem_filter.mp ht
  unfold i
  rw [dite_eq_left hx]
  exact (he x hx).choose_spec.2

theorem Cover.alice {P : Finset X → Prop} (hc : Cover S (2^k) P)
    (h : ∀ R, P R → BobOn f R T b) : BobOn f S T (b+k) := by
  by_cases hn : S.Nonempty
  · obtain ⟨D,_,hd,i,hi⟩ := hc.select hn
    exact Rank.alice i ((Fintype.card_coe D).le.trans hd)
      (fun j => (h _ (hi j).1).restrict (hi j).2 Subset.rfl)
  exact ⟨_,BobProtocol.leaf (fun _ => 0) _,fun x hx => (hn ⟨x,hx⟩).elim⟩

theorem Cover.bob {P : Finset Y → Prop} (hc : Cover T (2^k) P)
    (h : ∀ W, P W → BobOn f S W b) : BobOn f S T (b+k) := by
  by_cases hn : T.Nonempty
  · obtain ⟨D,_,hd,i,hi⟩ := hc.select hn
    exact Rank.bob i ((Fintype.card_coe D).le.trans hd)
      (fun j => (h _ (hi j).1).restrict Subset.rfl (hi j).2)
  exact ⟨_,BobProtocol.leaf (fun _ => 0) _,fun _ _ y hy => (hn ⟨y,hy⟩).elim⟩

theorem Dictionary.restrict {W : Finset Y} (h : Dictionary f S T V n) (hw : W ⊆ T) :
    Dictionary f S W V n := by
  obtain ⟨D,hD,hS,h⟩ := h
  exact ⟨D,hD,hS,fun y hy => h y (hw hy)⟩

theorem rounds [Fintype X] (hl : finrank ℝ V ≤ 2^l)
    (hd : ∀ A ⊆ S, A.Nonempty → Dictionary f A T V n) (hr : drk f S T < 2^d) :
    BobOn f S T (d*(l+n)) := by
  induction d generalizing S T with
  | zero =>
    rw [pow_zero] at hr
    exact (drk_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr))).protocol _
  | succ d ih =>
    rw [pow_succ'] at hr
    rw [Nat.succ_mul]
    rcases stage hd hr (2^l) Subset.rfl (hl.trans (Nat.le_add_left _ _)) with h|h
    · rw [← pow_add] at h
      refine h.alice ?_
      rintro R ⟨hR,hk⟩
      exact ih (fun A ha => hd A (ha.trans hR)) hk
    refine (h.bob ?_).mono (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    rintro W ⟨hW,hk⟩
    exact ih (fun A ha hn => (hd A ha hn).restrict hW) hk

/-- The stage speaker is fixed by public data. Even the additive bit for
choosing a speaker can be avoided. -/
theorem explicit [Fintype X] [Fintype Y]
    (hr : (Matrix.of f).rank ≤ 2^d) (hl : finrank ℝ V ≤ 2^l)
    (hd : ∀ A ⊆ S, A.Nonempty → Dictionary f A T V n) :
    BobOn f S T ((d+1)*(l+n)) := by
  exact rounds hl hd (((drk_le f S T).trans hr).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self d)))

theorem elimination : Elimination := by
  intro X Y _ _ f S T d l n V hd hr hl hD
  exact (explicit hr hl hD).mono (Nat.mul_le_mul (by omega) (by omega))

#print axioms explicit
#print axioms elimination

end LogRank.Trace
