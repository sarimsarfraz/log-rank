module
public import LogRank.MonoidTest
public import LogRank.SolvableSquare.Cancel
public import LogRank.MonoidRows.Posterior
public import LogRank.Stretched.Square.Monomial

/-!
# The random coefficient polynomial over the set of positions

The coefficient at J sums all eligible letters that have exactly J
as their parent set. The choice of complement uses only the label
and the total of the row. The shift and the sign tests are common
to all letters in this polynomial.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open MonoidRows Entropy.Law
variable {I : Type} [Fintype I] [DecidableEq I]


variable (η : Law (Key P)) (K : ℝ) (D : ℕ) (u : Key P → G → ℂ) (dec : Key P → Key P → Key P)
    (X : I → Key P)

structure Ready (a : Key P) : Prop where
  total : (∑ i, X i) ≠ bad
  pos : 0 < η a
  degree : (J η K X a).card ≤ D
  add : a + dec a (∑ i, X i) = ∑ i, X i
  support : ∀ g : G, Supported P (row X) (J η K X a)
    (shift g (u a) * charVal (dec a (∑ i, X i)))

def token (g : G) (ω : Noise I G) (a : Key P) : ℂ :=
  if Ready η K D u dec X a then
    test P (row X) (J η K X a) ω (shift g (u a) * charVal (dec a (∑ i, X i)))
  else 0

def poly (g : G) (ω : Noise I G) : Finset I → ℂ :=
  Stretched.Square.coeff univ (J η K X)
    (fun a => (p η (Fintype.card I) (∑ i, X i) a : ℂ) * token η K D u dec X g ω a)

def squareMean (I : Type) [Fintype I] [DecidableEq I] : ℝ :=
  (η.samples I).E fun X => (uniform G).E fun g => (uniform (Noise I G)).E fun ω =>
    Stretched.squareMass (Stretched.sets I D) (poly η K D u dec X g ω)

variable {η K D u dec X}

theorem ready_of_usable (hu : ∀ a, Coeff (charVal a) (u a))
    {j : I} {t : (I → Key P) × (I → Key P)} (ht : 0 < draw η I t)
    (h : Usable η K (fun x => x ≠ bad) dec j t)
    (hd : (J η K t.1 (t.2 j)).card ≤ D) :
    Ready η K D u dec t.1 (t.2 j) := by
  have he := (coupling η I).same t ht
  have hs := (draw η I).le_push Prod.snd t
  rw [(coupling η I).right] at hs
  have hp := Law.tensor_pos (fun _ : I => η) (ht.trans_le hs) j
  refine ⟨h.1,hp,hd,?_,fun g => usable_support (fun _ h => h) he h ((hu _).shift g)⟩
  rw [h.2.1,add_rest,he]

end LogRank.SolvableSquare
