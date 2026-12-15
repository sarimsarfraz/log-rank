module
public import LogRank.DyadicTree.Coset
public import LogRank.QueryAudit.Binary

/-! From a monochromatic affine copy to a parity decision tree. -/
@[expose] public section
noncomputable section
namespace LogRank.DyadicTree
open Finset Real
open scoped Classical


variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The same cost B works for all ambient groups and all signs of
sparsity at most r, including the restrictions reached by the tree. -/
def Constant (r : ℕ) (B : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], (∀ a : G, a+a=0) →
    ∀ f : G → Bool, sparsity f ≤ r →
      ∃ (J : Type) (_ : AddCommGroup J) (_ : Fintype J) (ι : J →+ G) (x : G),
        Function.Injective ι ∧
        log (Nat.card G:ℝ) - log (Nat.card J:ℝ) ≤ B * log 2 ∧
        ∀ y, f (x+ι y) = f x

private def valid (r : ℕ) : Invariant := fun G _ _ Q f =>
  (∀ a : G, a+a=0) ∧ (∀ q, Q q) ∧ sparsity f ≤ r

variable {r : ℕ} {B : ℝ}

/-- The query permissions are inherited by surjectivity of restriction
of characters to a subgroup. Each round uses the same sparsity cap. -/
private theorem one (h : Constant r B) (hb : 0 ≤ B) :
    OneRound (valid r) (1+B) := by
  intro G _ _ Q f hf
  obtain ⟨hG,hQ,hs⟩ := hf
  by_cases hu : 2 ≤ sparsity f
  · right
    obtain ⟨J,_,_,ι,x,hi,hc,he⟩ := h G hG f hs
    obtain ⟨A,ha,hb',hchild⟩ := (branch ι x hi hc he hQ).step hu
    refine ⟨A,ha,hb'.trans (le_add_of_nonneg_left zero_le_one),fun a =>
      ⟨hchild a,?_,?_,(sparsity_slice_le _ _ _).trans hs⟩⟩
    · intro t
      exact Subtype.ext (hG t)
    · intro t
      obtain ⟨q,hq⟩ := res_surjective (ann A) t
      exact ⟨q,hQ q,hq⟩
  left
  refine ⟨_,Queries.all_support (f := f) (fun q _ => hQ q),?_⟩
  exact (show (sparsity f:ℝ) ≤ 1 by exact_mod_cast (show sparsity f ≤ 1 by omega)).trans
    (le_add_of_nonneg_right hb)

theorem queries (h : Constant r B) (hb : 0 ≤ B)
    (hG : ∀ a : G, a+a=0) (f : G → Bool) (hs : sparsity f ≤ r) :
    ∃ m, Queries (fun _ => True) f m ∧
      (m:ℝ) ≤ 8*(1+B)*log (2*(sparsity f:ℝ)) :=
  rounds (by positivity) (one h hb) ⟨hG,fun _ => trivial,hs⟩

theorem parity {n : ℕ} (h : Constant r B) (hb : 0 ≤ B)
    (f : Cube n → Bool) (hs : sparsity f ≤ r) :
    (QueryAudit.parityDepth f:ℝ) ≤ 8*(1+B)*log (2*(sparsity f:ℝ)) := by
  obtain ⟨m,hq,hb'⟩ := queries h hb (cube_double n) f hs
  exact (Nat.cast_le.mpr (QueryAudit.parity_optimal.mp
    (hq.toParityTree (cube_double n)))).trans hb'

theorem rank_one {n : ℕ} (f : Cube n → Bool) (hs : sparsity f ≤ 1) :
    QueryAudit.parityDepth f ≤ 1 := by
  have hq := Queries.all_support (Q := fun _ => True) (f := f) (fun _ _ => trivial)
  exact (QueryAudit.parity_optimal.mp (hq.toParityTree (cube_double n))).trans hs

end LogRank.DyadicTree
