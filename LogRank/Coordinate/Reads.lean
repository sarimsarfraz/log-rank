module
public import LogRank.Charts.Entries

/-! Adaptive queries to homomorphisms with small codomain. -/
@[expose] public section
noncomputable section
namespace LogRank.Coordinate
open Finset Module Charts
open scoped Classical

variable {G H A B : Type} [Group G] [Group H] {d e M : ℕ}

/-- Each query returns the image of the input under a homomorphism.
Future queries may depend arbitrarily on the previous answers. -/
inductive Reads (M : ℕ) : ℕ → (G → A) → Prop where
  | pure (a : A) : Reads M 0 (fun _ => a)
  | step {Q : Type} [Group Q] [Fintype Q] {d : ℕ} {f : G → A} (q : G →* Q)
      (hq : Fintype.card Q ≤ M) (F : Q → G → A) (hf : ∀ z, Reads M d (F z))
      (he : ∀ g, f g = F (q g) g) : Reads M (d+1) f
  | weaken {d e : ℕ} {f : G → A} (h : Reads M d f) (he : d ≤ e) : Reads M e f

namespace Reads

variable {f : G → A}

lemma const (a : A) : Reads M d (fun _ : G => a) := (pure a).weaken (Nat.zero_le _)

lemma one [Fintype H] (q : G →* H) (hq : Fintype.card H ≤ M) (F : H → A) :
    Reads M 1 (fun g => F (q g)) :=
  .step q hq (fun z _ => F z) (fun _ => .pure _) (fun _ => rfl)

lemma bind (hf : Reads M d f) (F : A → G → B) (hF : ∀ a, Reads M e (F a)) :
    Reads M (d+e) (fun g => F (f g) g) := by
  induction hf with
  | pure a => simpa using hF a
  | @step Q _ _ n u q hq L _ he ih =>
    rw [Nat.succ_add]
    exact .step q hq (fun z g => F (L z g) g) ih (fun g => by rw [he g])
  | weaken _ h ih => exact ih.weaken (Nat.add_le_add_right h _)

lemma map (hf : Reads M d f) (F : A → B) : Reads M d (fun g => F (f g)) :=
  hf.bind (e := 0) (fun a _ => F a) (fun _ => .pure _)

lemma map₂ (hf : Reads M d f) {v : G → B} (hv : Reads M e v)
    {C : Type} (F : A → B → C) : Reads M (d+e) (fun g => F (f g) (v g)) :=
  hf.bind (fun a g => F a (v g)) (fun a => hv.map (F a))

lemma precomp (hf : Reads M d f) (p : H →* G) : Reads M d (fun h => f (p h)) := by
  induction hf with
  | pure a => exact .pure a
  | @step Q _ _ n u q hq L _ he ih =>
    exact .step (q.comp p) hq (fun z h => L z (p h)) ih (fun h => he (p h))
  | weaken _ h ih => exact ih.weaken h

end Reads

end LogRank.Coordinate
