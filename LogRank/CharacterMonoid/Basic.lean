module
public import LogRank.CharacterMonoid.Simple

/-!
# A finite monoid for irreducible products

The zero of this additive monoid is the trivial representation.
The extra, absorbing element collects all reducible products.
-/

@[expose] public section
noncomputable section
namespace LogRank.CharacterMonoid
open GroupEntropy Interaction Finset
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}


structure Key (P : Table G A) where
  val : Option A

namespace Key

@[match_pattern] def letter (a : A) : Key P := ⟨some a⟩
@[match_pattern] def bad : Key P := ⟨none⟩

@[elab_as_elim,cases_eliminator] def casesKey {motive : Key P → Sort*}
    (x : Key P) (letter : ∀ a, motive (letter a)) (bad : motive bad) : motive x := by
  obtain ⟨_|a⟩ := x
  · exact bad
  exact letter a

@[simp] theorem letter.injEq {a b : A} :
    ((letter a : Key P) = letter b) = (a=b) := by simp [letter]

theorem letter.inj {a b : A} (h : (letter a : Key P) = letter b) : a = b :=
  Option.some.inj (congrArg val h)

@[simp] theorem bad_ne_letter {a : A} : (bad : Key P) ≠ letter a := by simp [bad,letter]

@[simp] theorem letter_ne_bad {a : A} : (letter a : Key P) ≠ bad := bad_ne_letter.symm

def equivOption (P : Table G A) : Key P ≃ Option A where
  toFun
    | letter a => some a
    | bad => none
  invFun
    | some a => letter a
    | none => bad
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype (Key P) := Fintype.ofEquiv _ (equivOption P).symm

instance : Zero (Key P) := ⟨letter P.triv⟩

def merge : Key P → Key P → Key P
  | letter a, letter b =>
    if h : ∃ c, P.chi c = P.chi a * P.chi b then letter h.choose else bad
  | _, _ => bad

instance : Add (Key P) := ⟨merge⟩

@[simp] theorem bad_add (x : Key P) : bad + x = bad := by cases x <;> rfl
@[simp] theorem add_bad (x : Key P) : x + bad = bad := by cases x <;> rfl

theorem letter_add {a b c : A} :
    (letter a : Key P) + letter b = letter c ↔ P.chi c = P.chi a * P.chi b := by
  change merge _ _ = _ ↔ _
  change (if h : ∃ c, P.chi c = P.chi a * P.chi b then letter h.choose else bad) = _ ↔ _
  split
  · rename_i h
    rw [letter.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => P.chi_injective (h.choose_spec.trans e.symm)⟩
  rename_i h
  exact ⟨(fun e => (bad_ne_letter e).elim),fun e => (h ⟨c,e⟩).elim⟩

@[ext] theorem ext {x y : Key P} (h : ∀ c : A, x = letter c ↔ y = letter c) : x = y := by
  cases x with
  | letter c => exact ((h c).mp rfl).symm
  | bad =>
    cases y with
    | letter c => exact (h c).mpr rfl
    | bad => rfl

theorem comm (x y : Key P) : x + y = y + x := by
  cases x <;> cases y <;> try simp only [add_bad,bad_add]
  apply ext
  intro c
  rw [letter_add,letter_add,mul_comm]

theorem zero_left (x : Key P) : 0 + x = x := by
  cases x with
  | bad => exact add_bad _
  | letter a =>
    change letter P.triv + letter a = _
    apply letter_add.mpr
    ext g
    simp

theorem triple {a b c d : A} :
    (letter a : Key P) + letter b + letter c = letter d ↔
      P.chi d = P.chi a * P.chi b * P.chi c := by
  constructor
  · cases he : (letter a : Key P) + letter b with
    | bad => simp only [bad_add,bad_ne_letter,false_implies]
    | letter e => rw [letter_add, ← letter_add.mp he]; exact id
  intro ht
  obtain ⟨e,he⟩ := partial_product ht
  rw [letter_add.mpr he,letter_add,he,ht]

theorem assoc (x y z : Key P) : x + y + z = x + (y + z) := by
  cases x <;> cases y <;> cases z <;> try simp only [add_bad,bad_add]
  rename_i a b c
  rw [comm (letter a) (letter b + letter c)]
  apply ext
  intro d
  rw [triple,triple,mul_assoc,mul_comm (P.chi a)]

instance : AddCommMonoid (Key P) where
  add_assoc := assoc
  add_comm := comm
  zero_add := zero_left
  add_zero x := (comm _ _).trans (zero_left x)
  nsmul := nsmulRec

theorem letter_injective (P : Table G A) : Function.Injective (letter (P := P)) :=
  fun _ _ h => letter.inj h

theorem zero_ne_bad : (0 : Key P) ≠ bad := by
  change letter (P := P) P.triv ≠ bad
  exact letter_ne_bad

end Key
end LogRank.CharacterMonoid
