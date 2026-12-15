module
public import LogRank.PPTCounts.Split
public import LogRank.PPTCounts.Pattern
public import LogRank.PPTCounts.Bound
public import LogRank.PPTSample.Chains

/-! A fixed pattern of reflected sites costs one difference of a bounded function. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Counts
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample

variable {X A : Type} {B S R U V : X → Type}

variable [Fintype X] [DecidableEq X] [Fintype A] [∀ j, Fintype (B j)]
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
  [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

def changeIn (G : State (System A B S)) (n : X → ℕ) (b : Bits R) :=
  value G (width (kept b)) n -
    value G (width (kept b)) (n-width (Sites.Rest (stay b)))

variable {G : State (System A B S)}

lemma exact_cost (h : Symmetric G) (g : Picks V S) (a : Picks R V) (b : Bits R) :
    Mirror.conditional (marginal G g) (cut A B a (stay b)) = changeIn G (width V) b :=
  difference_at (stay b) h g a

omit [Fintype X] [DecidableEq X] [∀ j, DecidableEq (R j)] [∀ j, DecidableEq (V j)] in
lemma exists_picks (h : width R ≤ width V) : Nonempty (Picks R V) :=
  ⟨fun j => Classical.choice (Function.Embedding.nonempty_of_card_le (h j))⟩

lemma change_nonneg (h : Symmetric G) {n : X → ℕ} (hl : width R ≤ n) (hu : n ≤ width S)
    (b : Bits R) : 0 ≤ changeIn G n b := by
  let g := takeSites hu
  obtain ⟨a⟩ := exists_picks (hl.trans_eq (width_slots n).symm)
  have he := exact_cost h g a b
  rw [width_slots] at he
  exact (Mirror.nonneg _ _).trans_eq he

omit [Fintype X] [DecidableEq X] in
lemma complementary (b : Bits R) :
    width R - width (Sites.Rest (stay b)) = width (kept b) := by
  rw [rest_card]
  funext j
  exact Nat.sub_sub_self (width_mono (stay b) j)

variable [Nonempty A] [∀ j, Nonempty (B j)] {H : State (System A (Flagged B) S)}

theorem average (h : Symmetric H) (hk : ∀ j, 0 < width S j)
    (hm : ∀ j, width R j ≤ (3*width S j+3)/4) (hd : 0 ≤ Multi.budget A B R) (b : Bits R) :
    (equiprobable (∀ j, Length (width S j))).E
      (fun l => changeIn H (fun j => (l j).val) b) ≤
      8 * Multi.budget A B R * Multi.fraction R S := by
  apply Sample.chains hk hm (width_mono (outside (stay b))) (value H (width (kept b))) hd
  intro n hn hn'
  rw [complementary] at hn
  exact bounded h (stay b) n hn hn'

end LogRank.PPT.Counts
