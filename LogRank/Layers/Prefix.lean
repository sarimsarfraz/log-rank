module
public import LogRank.Layers.Cost
public import LogRank.Layers.Letter

/-! A descending product of all letters. The degree bound survives every prefix. -/
@[expose] public section
noncomputable section
namespace LogRank.Layers
open AltChart AltSlots GroupEntropy Interaction.Clifford Chief Charts Coordinate Finset
open scoped Classical Matrix

variable {G H Γ ι A : Type} [Group G] [Group H] [Group Γ]
  [Fintype G] [Fintype H] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype A]

variable {r : ℕ} {B : ℝ} {R : Series G B} (D : ∀ i, Letter R r i)

abbrev Source := ∀ i, (D i).D

def images (i : Fin R.depth) (x : (D i).D) : G := (D i).a x

theorem covers : Function.Surjective (R.evaluation (images D)) := by
  apply R.evaluation_surjective
  · intro i hi q
    obtain ⟨x,hx⟩ := (D i).big hi q
    exact ⟨_,⟨x,rfl⟩,hx⟩
  intro i hi
  obtain ⟨x,hx⟩ := (D i).small hi
  exact ⟨x,congrArg Subtype.val hx⟩

def partialWord (n : ℕ) (z : Source D) : R.N n :=
  ⟨word (R.letters (images D) z) n,R.word_mem fun i _ => by
    rw [Series.letters]
    split
    · exact R.T_le i (Subtype.property _)
    · exact one_mem _⟩

def inclusion (R : Series G B) (n : ℕ) :
    R.N n ≃* (R.N n).subgroupOf (R.N (n+1)) :=
  (Subgroup.subgroupOfEquivOfLe (R.monotone (Nat.le_succ n))).symm

def letter (i : Fin R.depth) (z : Source D) : R.N (i.val+1) :=
  Subgroup.inclusion (R.T_le i) ((D i).a (z i))

lemma prefix_succ (n : ℕ) (hn : n < R.depth) :
    partialWord D (n+1) = (fun z => letter D ⟨n,hn⟩ z *
      (inclusion R n (partialWord D n z) : R.N (n+1))) := by
  funext z
  apply Subtype.ext
  change word (R.letters (images D) z) (n+1) = images D ⟨n,hn⟩ (z ⟨n,hn⟩) *
    word (R.letters (images D) z) n
  rw [word_succ,Series.letters,dite_eq_left hn]

lemma fits_letter (i : Fin R.depth) :
    Fits r ((R.N i).subgroupOf (R.N (i.val+1))) (letter D i) := by
  intro ι A _ _ _ U hU hr P u hu C j
  exact ((D i).fits ι A U hU hr P u hu C j).precomp
    (Pi.evalMonoidHom (fun i => (D i).D) i)

theorem prefix_cost (n : ℕ) (hn : n ≤ R.depth) : Cost r (partialWord D n) := by
  induction n with
  | zero => exact Cost.const 1
  | succ n ih =>
    rw [prefix_succ D n hn]
    exact ((ih (Nat.le_of_succ_le hn)).push (inclusion R n).toMonoidHom
      (inclusion R n).surjective).next (fits_letter D ⟨n,hn⟩)

end LogRank.Layers
