module

public import LogRank.MultiplicativeWalk.TraceRank
public import LogRank.Trace.Lists

/-!
# Public elimination and guessing high traces
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

namespace Traces
open Fractional Real
variable {W Z : Submodule ℝ (X → ℝ)} {S A : Finset X} {T : Finset Y}
  {g : X → Bool} {f : X → Y → Bool} {k N d L n B : ℕ} {R : Fin k → Finset X}
  {δ : ℝ}
variable [Fintype X] [Fintype Y]

def bobBudget (k N B : ℕ) := B + 1 + Nat.clog 2 (N^k+1)

lemma finish {D : Finset (Finset X)}
    (ht : Terminal (k*δ*d) B) (hd : dim W A ≤ d) (hδ : 0 < δ)
    (hc : D.card ≤ N) (hs : ∀ R ∈ D, R ⊆ A)
    (hp : ∀ y : Y, Flat A (fun x => f x y) ∨
        ∃ R : Fin k → Finset X, (∀ i, R i ∈ D ∧ (1-δ) * dim W A < dim W (R i)) ∧
          Decomposition W A (fun x => f x y) R) :
    On f A univ (bobBudget k N B) := by
  let H := D.filter fun R => (1-δ) * dim W A < dim W R
  let P (y : Y) : Option (Fin k → H) → Prop
    | none => Flat A (fun x => f x y)
    | some R => Decomposition W A (fun x => f x y) (fun i => (R i).val)
  have hP (y) : ∃ j, P y j := by
    rcases hp y with hh|⟨R,hR,he⟩
    · exact ⟨none,hh⟩
    exact ⟨some (fun i => ⟨R i,mem_filter.mpr (hR i)⟩),he⟩
  choose a ha using hP
  have hr (j) (y) (hy : y ∈ univ.filter (fun y => a y = j)) : P y j := by
    rw [← (mem_filter.mp hy).2]
    exact ha _
  have hh : Fintype.card (Option (Fin k → H)) ≤ N^k+1 := by
    rw [Fintype.card_option,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.succ_le_succ (Nat.pow_le_pow_left ((card_filter_le ..).trans hc) k)
  refine (On.bob a ?_).mono (Nat.add_le_add_left (Nat.clog_mono_right _ hh) (B+1))
  intro j
  cases j with
  | none => exact flat_columns (hr none)
  | some R =>
    exact (named (R := fun i => (R i).val) ht hd hδ
      (fun i => hs _ (mem_filter.mp (R i).property).1)
      (fun i => (mem_filter.mp (R i).property).2) (hr (some R))).mono (Nat.le_succ _)

omit [Fintype X] [Fintype Y] in
lemma empty (h : ¬ A.Nonempty) : On f A T n :=
  ⟨_,Protocol.leaf false _,fun x hx => (h ⟨x,hx⟩).elim⟩

/-- Publicly remove witnesses until a high-trace protocol is possible.
One dimension of the auxiliary space disappears at every deletion. -/
theorem prune_traces (ht : Terminal (k*δ*d) B)
    (hd : dim W S ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hp : Adaptive f W Z N k δ)
    (m : ℕ) (ha : A ⊆ S) (hm : finrank ℝ Z ≤ finrank ℝ (Trace.vanish Z A) + m) :
    ∃ C ⊆ A, On f C univ (bobBudget k N B) ∧
      ∃ E : Finset (Finset X), E.card ≤ m*N ∧
        (∀ R ∈ E, R ⊆ S ∧ (dim W R:ℝ) ≤ (1-δ)*dim W S) ∧
        ∀ x ∈ A, x ∈ C ∨ ∃ R ∈ E, x ∈ R := by
  induction m using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    by_cases hn : A.Nonempty
    swap
    · exact ⟨A,Subset.rfl,empty hn,∅,Nat.zero_le _,by simp,fun _ hx => Or.inl hx⟩
    obtain ⟨D,hc,hs,_,hh⟩ := hp A hn
    rcases hh with hh|⟨z,hz,h₀,he⟩
    · exact ⟨A,Subset.rfl,finish ht ((dim_mono _ ha).trans hd) hδ hc hs hh,
        ∅,Nat.zero_le _,by simp,fun _ hx => Or.inl hx⟩
    have hr := Trace.progress hz h₀
    have hb := (Trace.vanish Z (A.filter fun x => z x = 0)).finrank_le
    cases m with
    | zero => omega
    | succ m =>
      have hma : finrank ℝ Z ≤ finrank ℝ (Trace.vanish Z (A.filter fun x => z x = 0)) + m :=
        by omega
      obtain ⟨C,hC,hf,E,hE,hr',hx⟩ := ih m (Nat.lt_succ_self _)
        ((filter_subset _ _).trans ha) hma
      let P (R : Finset X) := (dim W R:ℝ) ≤ (1-δ)*dim W A
      refine ⟨C,hC.trans (filter_subset ..),hf,E ∪ D.filter P,?_,?_,?_⟩
      · rw [Nat.succ_mul]
        exact (card_union_le ..).trans (Nat.add_le_add hE ((card_filter_le ..).trans hc))
      · intro R hR
        rcases mem_union.mp hR with hR|hR
        · exact hr' R hR
        obtain ⟨hR,hP⟩ := mem_filter.mp hR
        exact ⟨(hs _ hR).trans ha,le_trans hP (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (dim_mono W ha)) (by linarith))⟩
      intro x h
      by_cases hz : z x = 0
      · rcases hx x (mem_filter.mpr ⟨h,hz⟩) with hc|⟨R,hR,he⟩
        · exact Or.inl hc
        exact Or.inr ⟨R,mem_union_left _ hR,he⟩
      obtain ⟨R,hR,hx,hP⟩ := he x h hz
      exact Or.inr ⟨R,mem_union_right _ (mem_filter.mpr ⟨hR,hP⟩),hx⟩

#print axioms prune_traces

end Traces

end LogRank.MultiplicativeWalk
