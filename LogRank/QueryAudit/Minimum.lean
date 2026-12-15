module
public import LogRank.QueryAudit.Mask
public import LogRank.QueryAudit.Character
public import LogRank.Restriction

/-! Minimum actual path cost, with an elementary existence proof by Fourier inversion. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

theorem some_mask (f : Cube n → Bool) :
    ∃ k, ∃ t : MaskTree n, t.run readMask = f ∧ ∀ x, t.bits readMask (fun _ => 1) x ≤ k :=
  ⟨_,(parity_iff f _).mp ((Queries.all_support (Q := fun _ => True)
    (fun _ _ => trivial)).toParityTree (cube_double n))⟩

theorem some_char (f : G → Bool) :
    ∃ k, ∃ t : CharTree G, t.run observe = f ∧ ∀ x, t.bits observe price x ≤ k := by
  have hq := Queries.all_support (f := f) (Q := fun _ => True) (fun _ _ => trivial)
  refine ⟨_,(character_iff f _).mp (hq.toCharacterTree
    (b := Nat.clog 2 (Fintype.card G)) ?_)⟩
  intro q _
  rw [← count_eq q]
  exact Nat.clog_mono_right 2 (card_image_le.trans (le_of_eq card_univ))

/-- Least worst-case number of subset parity queries on actual inputs. -/
def parityDepth (f : Cube n → Bool) := Nat.find (some_mask f)

/-- Least worst-case total bit price of the character answers on actual inputs. -/
def charCost (f : G → Bool) := Nat.find (some_char f)

theorem parity_optimal {f : Cube n → Bool} {k : ℕ} : ParityTree f k ↔ parityDepth f ≤ k := by
  constructor
  · exact fun h => Nat.find_min' (some_mask f) ((parity_iff _ _).mp h)
  · exact fun h => ((parity_iff _ _).mpr (Nat.find_spec (some_mask f))).mono h

theorem char_optimal {f : G → Bool} {k : ℕ} : CharacterTree f k ↔ charCost f ≤ k := by
  constructor
  · exact fun h => Nat.find_min' (some_char f) ((character_iff _ _).mp h)
  · exact fun h => ((character_iff _ _).mpr (Nat.find_spec (some_char f))).mono h

lemma char_at_min (f : G → Bool) : CharacterTree f (charCost f) :=
  char_optimal.mpr le_rfl

lemma parity_at_min (f : Cube n → Bool) : ParityTree f (parityDepth f) :=
  parity_optimal.mpr le_rfl

end LogRank.QueryAudit
