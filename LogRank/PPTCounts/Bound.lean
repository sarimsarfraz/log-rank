module
public import LogRank.PPTCounts.Complement
public import LogRank.PPTMulti.Spec

/-! The range of any entropy profile change is independent of the other dimensions. -/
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

lemma between {G : State (System A B S)} (h : Symmetric G)
    (U : X → Type) [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (n : X → ℕ) (hu : width U ≤ n) (hn : n ≤ width S) :
    |value G (width U) n| ≤ log (Fintype.card (System A B U):ℝ) := by
  let e := takeSites hn
  have he : width (slots n) = n := width_slots n
  have hx : width U ≤ width (slots n) := hu.trans_eq he.symm
  let f : Picks U (slots n) := fun j => Classical.choice (Function.Embedding.nonempty_of_card_le (hx j))
  have hp := value_eq (h.marginal e) f
  rw [he] at hp
  rw [← value_at h e _ he.ge,hp]
  exact abs_le.mpr ⟨Mirror.potential_lower _,Mirror.potential_upper _⟩

variable [Nonempty A] [∀ j, Nonempty (B j)]

omit [DecidableEq A] [∀ j, DecidableEq (B j)] in
lemma log_card_flagged (A : Type) [Fintype A] [Nonempty A] (B U : X → Type)
    [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)] [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] :
    log (Fintype.card (System A (Flagged B) U):ℝ) = Multi.budget A B U := by
  rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  congr 1
  simp only [Coords,Flagged,Flags.Site,Fintype.card_pi,prod_const,card_univ,Fintype.card_prod,
    Fintype.card_bool,Nat.cast_prod,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  rw [Real.log_prod (by intros; positivity)]
  simp only [Real.log_pow,mul_comm]

omit [DecidableEq X] [DecidableEq A] [∀ j, DecidableEq (B j)] [Nonempty A] [∀ j, DecidableEq (R j)]
    [∀ j, DecidableEq (U j)] in
lemma monotone (A : Type) [Fintype A] (B : X → Type) [∀ j, Fintype (B j)]
    [∀ j, Nonempty (B j)] (h : width U ≤ width R) :
    Multi.budget A B U ≤ Multi.budget A B R := by
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  have hc : 1 ≤ (Fintype.card (B j):ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h j)) (log_nonneg (by linarith only [hc]))

omit [∀ j, DecidableEq (R j)] in
lemma bounded {G : State (System A (Flagged B) S)} (h : Symmetric G)
    (e : Picks U R) (n : X → ℕ) (hu : width U ≤ n) (hn : n ≤ width S) :
    |value G (width U) n| ≤ Multi.budget A B R := by
  apply (between h U n hu hn).trans
  rw [log_card_flagged]
  exact monotone A B (width_mono e)

end LogRank.PPT.Counts
