module
public import LogRank.Fractional.Sparse.Correction
public import LogRank.Fractional.Domain.Dense

/-!
# Protocol recursion with two decreasing parameters

A stage navigates the margin decomposition and then resolves a proper
cut or uses a bounded-rank completion. Start in the full ambient group.
Even when the product set is very sparse, the matching argument works
on the first stage, so we need no separate initial exchange of coset
indices.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Finset Margin
open scoped Classical

variable {G H I : Type} [Group G] [Group H] [Fintype G]
variable {D : I → Frame G H} {J : Finset I}
variable {A B : Finset G} {f : G → Bool} {N δ α : ℝ} {b s r : ℕ}

def Covers (A B : Finset G) (D : I → Frame G H) (J : Finset I) (α : ℝ) : Prop :=
  ∀ {L : Type} [Group L] [Fintype L] (C : Frame G L), ∃ Ω : Finset G, Ω.Nonempty ∧
    ∀ z ∈ C.pull (productSet A B), z ∉ C.exceptions D J → C.Covered A B Ω α z

def levelCost (r s : ℕ) (δ α : ℝ) :=
  leafCost r s α + rounds δ * (2 * Nat.clog 2 (splitCap r δ α))

theorem solve (h : Popular A B N δ) (hs : 1 ≤ s) (ht : J.card ≤ s)
    (hr : 1 ≤ r) (hrk : rankOn (productMatrix f) A B ≤ r)
    (ha : 0 < α) (ha' : α ≤ δ) (hw : Covers A B D J α)
    (hb : Budget G (2*rankCap r α) b) (t : ℕ) :
    ∀ {L : Type} [Group L] [Fintype L] (C : Frame G L), (C.cutters D J).card ≤ t →
      Solves A B f C (b + (t+1)*levelCost r s δ α) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro L _ _ C hc
    let a := b + t * levelCost r s δ α
    let m := 2 * Nat.clog 2 (splitCap r δ α)
    let P : Frame.Demand G := fun {_} _ _ E n =>
      Solves A B f E (a + leafCost r s α + n*m)
    have ht' : tolerance r α ≤ δ/4 := (tolerance_le _ _).trans (by linarith only [ha'])
    rw [Nat.succ_mul]
    suffices hP : P C (rounds δ) by
      unfold P a m levelCost at hP
      simpa only [Nat.add_assoc,levelCost] using hP
    refine C.descend h.gap (tolerance_pos r ha) ht' P ?_ ?_
    · intro U _ _ E he hm n
      obtain ⟨Ω,hΩ,hcover⟩ := hw E
      refine Solves.mono (leaf hs ht hr hrk hΩ ha (ha'.trans h.one) hm hcover hb
        (show b ≤ a from Nat.le_add_right _ _) ?_) (Nat.le_add_right _ _)
      intro i hi w
      have hle := (card_le_card (he.cutters_subset D J)).trans hc
      have hlt := (Frame.cutters_lt hi w).trans_le hle
      exact (ih _ hlt _ le_rfl).mono (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)) _)
    intro U _ _ E _ K z hi n hn
    have hle : K.index ≤ splitCap r δ α :=
      Nat.cast_le (α := ℝ) |>.mp (hi.trans (Nat.le_ceil _))
    unfold P
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (split K z hn).mono (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hle)) _)

theorem protocol (h : Popular A B N δ) (hs : 1 ≤ s) (ht : J.card ≤ s)
    (hr : 1 ≤ r) (hrk : rankOn (productMatrix f) A B ≤ r)
    (ha : 0 < α) (ha' : α ≤ δ) (hw : Covers A B D J α)
    (hb : Budget G (2*rankCap r α) b) :
    Protocol (fun x : A => fun y : B => f (x.val*y.val))
      (b + (s+1)*levelCost r s δ α) := by
  have hc : ((Frame.base G).cutters D J).card ≤ s := (card_filter_le _ _).trans ht
  have hv := solve h hs ht hr hrk ha ha' hw hb s (Frame.base G) hc
  exact (hv A Subset.rfl B Subset.rfl id id
    (fun x _ y _ => Frame.eval_base (x*y))).protocol

end LogRank.Fractional.Sparse
