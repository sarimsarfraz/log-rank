module

public import LogRank.MultiplicativeWalk.TraceStage

/-!
# Protocol reduction for adaptive dictionaries of traces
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

lemma announce {C : Finset X} {E : Finset (Finset X)}
    (hc : E.card ≤ L*N) (ha : ∀ x ∈ S, x ∈ C ∨ ∃ R ∈ E, x ∈ R)
    (h₀ : On f C T n) (h₁ : ∀ R ∈ E, On f R T n) :
    On f S T (n + Nat.clog 2 (L*N+1)) := by
  let R : Option E → Finset X
    | none => C
    | some r => r.val
  have hR (x) (hx : x ∈ S) : ∃ j, x ∈ R j := by
    rcases ha x hx with hx'|⟨B,hB,hx'⟩
    · exact ⟨none,hx'⟩
    exact ⟨some ⟨B,hB⟩,hx'⟩
  let a (x : X) : Option E := if hx : x ∈ S then (hR x hx).choose else none
  have hr (j) : (S.filter fun x => a x = j) ⊆ R j := by
    intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    rw [← he]
    unfold a
    rw [dite_eq_left hs]
    exact (hR x hs).choose_spec
  have hb : Fintype.card (Option E) ≤ L*N+1 := by
    rw [Fintype.card_option,Fintype.card_coe]
    exact Nat.succ_le_succ hc
  refine (On.alice a ?_).mono (Nat.add_le_add_left (Nat.clog_mono_right _ hb) _)
  intro j
  cases j with
  | none => exact h₀.restrict (hr none) Subset.rfl
  | some r => exact (h₁ _ r.property).restrict (hr (some r)) Subset.rfl

variable [Fintype X] [Fintype Y]

/-- Zero-dimensional restrictions force all remaining columns to be constant
by the decomposition property, even if the current row set is empty. -/
lemma bottom (hp : Adaptive f W Z N k δ) (hz : dim W S = 0) :
    On f S univ (bobBudget k N B) := by
  by_cases hn : S.Nonempty
  swap
  · exact empty hn
  refine (flat_columns (n := B) ?_).mono (Nat.le_add_right _ _)
  intro y _
  obtain ⟨_,_,_,h,_⟩ := hp S hn
  rcases h y with hf|⟨R,_,hr⟩
  · exact hf
  obtain ⟨v,hv,he⟩ := hr.fits
  rw [Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at hv
  obtain ⟨x,hx⟩ := hn
  exact (sign_ne _ ((he x hx).symm.trans (congrFun hv x))).elim

theorem iterate (ht : Terminal (k*δ*d) B)
    (hd : dim W S ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hp : Adaptive f W Z N k δ) (hl : finrank ℝ Z ≤ L)
    (m : ℕ) (hm : (1-δ)^m * dim W S < 1) :
    On f S univ (bobBudget k N B + m * Nat.clog 2 (L*N+1)) := by
  induction m generalizing S with
  | zero =>
    rw [pow_zero,one_mul] at hm
    have hz : dim W S < 1 := by exact_mod_cast hm
    rw [zero_mul,add_zero]
    exact bottom hp (by omega)
  | succ m ih =>
    obtain ⟨C,_,hf,E,hc,he,ha⟩ := prune_traces ht hd hδ hδ' hp L (A := S) Subset.rfl
      (by omega)
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine announce hc ha (hf.mono (Nat.le_add_right _ _)) ?_
    intro R hR
    obtain ⟨hr,hb⟩ := he R hR
    refine ih ((dim_mono _ hr).trans hd) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb
      (pow_nonneg (show 0 ≤ 1-δ by linarith) m)) ?_
    rwa [← mul_assoc,← pow_succ]

theorem adaptive_bound : AdaptiveBound := by
  intro X Y _ _ f W Z d N L k B δ hd hδ hδ' hv hl hp ht
  have hs : dim W univ ≤ d := (Submodule.finrank_map_le _ _).trans hv
  have hm := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show (dim W univ:ℝ) ≤ d by exact_mod_cast hs)
    (pow_nonneg (show 0 ≤ 1-δ by linarith) _)) (enough hd hδ hδ')
  obtain ⟨g,hg,he⟩ := iterate ht hs hδ hδ' hp hl _ hm
  have he' : g = f := funext fun x => funext fun y => he x (mem_univ _) y (mem_univ _)
  rw [he'] at hg
  simpa only [traceBill,bobBudget,Nat.add_assoc] using hg

#print axioms adaptive_bound

end Traces

end LogRank.MultiplicativeWalk
