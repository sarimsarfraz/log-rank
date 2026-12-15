module
public import LogRank.IteratedTrace.Space

/-! A finite game of trace choices against arbitrary row restrictions. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}

variable [NeZero k]

def side (A : Finset X) (L : Fin k → Finset X) (b : Bool) : Finset X :=
  A.filter fun x => decide (x ∈ L 0) = b

def Flat (f : X → ℝ) (A : Finset X) : Prop := ∃ c : ℝ, ∀ x ∈ A, f x = c

/-- On each row restriction the column must be constant, or Bob
can name k nonempty traces. After Alice announces membership in the
first trace, the next space is the sum of the k restriction kernels. -/
def Play (D : I → Finset X) (k : ℕ) [NeZero k] (f : X → ℝ) :
    ℕ → Finset X → Space X → Prop
  | 0,S,V => Fits V S f
  | h+1,S,V => Fits V S f ∧ ∀ A ⊆ S, A.Nonempty → Flat f A ∨
      ∃ J : Fin k → I, (∀ i, (A ∩ D (J i)).Nonempty) ∧
        ∀ b, Play D k f h (side A (D ∘ J) b) (cut V A (D ∘ J))

lemma Play.fits (hp : Play D k f h S V) : Fits V S f := by
  cases h with
  | zero => exact hp
  | succ _ => exact hp.1

lemma Play.restrict (hp : Play D k f h S V) (ha : A ⊆ S) : Play D k f h A V := by
  cases h with
  | zero => exact hp.fits.restrict ha
  | succ _ => exact ⟨hp.fits.restrict ha,fun _ hu => hp.2 _ (hu.trans ha)⟩

def Ready (D : I → Finset X) (k : ℕ) [NeZero k] (F : X → Y → ℝ)
    (h : ℕ) (S : Finset X) (T : Finset Y) (V : Space X) :=
  ∀ y ∈ T, Play D k (column F y) h S V

lemma Ready.restrict (hp : Ready D k F h S T V) (ha : A ⊆ S) (ht : Q ⊆ T) :
    Ready D k F h A Q V := fun _ hy => (hp _ (ht hy)).restrict ha

lemma Ready.rank [Fintype X] (hp : Ready D k F h S T V) :
    (block F S T).rank ≤ dim V S := rank_le fun y hy => (hp y hy).fits

/-- The fallback cost is tested only for actual submatrices. -/
def Finish (F : X → Y → ℝ) (r c : ℕ) : Prop :=
  ∀ S T, (block F S T).rank ≤ r → BobOn F S T c

theorem split {L : Fin k → Finset X}
    (hp : ∀ b, BobOn F (side A L b) T c) : BobOn F A T (c+1) := by
  choose g hg he using hp
  exact ⟨_,.alice (fun x => decide (x ∈ L 0)) g c hg,
    fun _ hx y hy => he _ _ (mem_filter.mpr ⟨hx,rfl⟩) y hy⟩

end LogRank.IteratedTrace
