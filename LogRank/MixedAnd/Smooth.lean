module
public import LogRank.MixedAnd.Path
public import LogRank.MixedSampling

/-!
# Smooth rank reduction

At least one of the public deletion procedures exhausts its side.
The corresponding player sends a round and a short list of witnesses.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset MixedSampling Fractional
open scoped Classical

variable {I X Y A : Type} {G : Game I X Y A}

def smoothBits (d c : ℕ) := (1 + (d + 2*c)) * t d

lemma count_words {W : Finset (Rect X Y)} {d c : ℕ}
    (hc : G.K.card + 1 ≤ 2^d) (hw : W.card ≤ G.K.card * 2^(2*c)) :
    t d * (words W (t d)).card < 2^smoothBits d c := by
  have he : W.card + 1 ≤ 2^(d+2*c) := by
    rw [pow_add]
    refine le_trans (b := (G.K.card+1)*2^(2*c)) ?_ (Nat.mul_le_mul_right _ hc)
    rw [Nat.succ_mul]
    exact Nat.add_le_add hw (one_le_pow₀ (by decide))
  have h := (card_words W (t d)).trans (Nat.pow_le_pow_left he _)
  rw [smoothBits,add_mul,one_mul,pow_add,pow_mul]
  exact (Nat.mul_le_mul_left _ h).trans_lt
    (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))

namespace Node
variable [Fintype I] [DecidableEq I] (N : Node G) {d c b n : ℕ}

theorem smooth (hc : G.K.card + 1 ≤ 2^d) (hd : 1 ≤ d)
    (he : G.evaluates c (b+1)) (hb : N.covered b) (hs : N.Smooth d)
    (h : ∀ u ⊆ N.U, ∀ v ⊆ N.V, 4 * N.mass u v ≤ 3 * N.L → On G.out u v n) :
    On G.out N.U N.V (n + smoothBits d c) := by
  obtain ⟨W,hw,hw'⟩ := N.witnesses he hb
  have hk := count_words hc (hw.trans (Nat.mul_le_mul_right _ N.card))
  by_cases hr : (N.rows W d (t d)).Nonempty
  · have hn : ¬(N.cols W d (t d)).Nonempty := fun hcol =>
      obstruction d G.K.card hd (by omega) N.S N.card (N.Good W d)
        (N.good_nil hr hcol) (N.extend hw' hs) N.realized
    exact (send_deleted (words W (t d)) col N.bigR hk hn
      (fun v hv hl => (h _ Subset.rfl v hv (le_of_not_gt hl)).flip)).flip
  exact send_deleted (words W (t d)) row N.bigL hk hr
    (fun u hu hl => h u hu _ Subset.rfl (le_of_not_gt hl))

end Node
end LogRank.MixedAnd
