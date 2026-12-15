module
public import LogRank.PPTWedge.Spec
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.PowersetCard

/-! Exterior coordinates and the orientations of each unordered basis element. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D F H I J K S : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype F] [Fintype H] [Fintype I] [Fintype J] [Fintype K] [Fintype S]

abbrev Space (F H : Type) [Fintype F] := {b : Finset H // b.card = Fintype.card F}

lemma dimension (F H : Type) [Fintype F] [Fintype H] :
    Fintype.card (Space F H) = (Fintype.card H).choose (Fintype.card F) :=
  Fintype.card_finset_len _

def frame (b : Space F H) : F ≃ ↥b.val :=
  (Fintype.equivFin F).trans (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, b.property])).symm

def order (b : Space F H) (π : Perm F) (i : F) : H := (frame b (π i)).val

omit [Fintype H] in
lemma order_injective (b : Space F H) (π : Perm F) : Function.Injective (order b π) :=
  fun _ _ e => π.injective ((frame b).injective (Subtype.ext e))

omit [Fintype H] in
lemma order_mem (b : Space F H) (π : Perm F) (i : F) : order b π i ∈ b.val :=
  (frame b (π i)).property

omit [Fintype H] in
lemma order_image (b : Space F H) (π : Perm F) : univ.image (order b π) = b.val := by
  ext a
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact order_mem b π i
  · intro h
    exact ⟨π.symm ((frame b).symm ⟨a, h⟩), by simp [order]⟩

omit [Fintype H] in
lemma order_eq {b c : Space F H} {π σ : Perm F} : order b π = order c σ ↔ b = c ∧ π = σ := by
  constructor
  · intro he
    have hb : b = c := Subtype.ext (by rw [← order_image b π, he, order_image])
    subst c
    exact ⟨rfl, Equiv.ext fun i => (frame b).injective (Subtype.ext (congrFun he i))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype H] in
lemma order_exists {x : F → H} (h : Function.Injective x) :
    ∃ (b : Space F H) (π : Perm F), x = order b π := by
  let b : Space F H := ⟨univ.image x, by rw [card_image_of_injective _ h, card_univ]⟩
  let f : F → ↥b.val := fun i => ⟨x i, mem_image_of_mem _ (mem_univ _)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ e => h (congrArg Subtype.val e), ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp ha
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨b, (Equiv.ofBijective f hf).trans (frame b).symm, ?_⟩
  funext i
  simp [order, f]

variable [DecidableEq F]

def phase (π : Perm F) : ℂ := ((Perm.sign π : ℤ) : ℂ)

lemma phase_sq (π : Perm F) : phase π * phase π = 1 := by
  rw [phase, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

lemma phase_one : phase (1 : Perm F) = 1 := by simp [phase]

lemma phase_mul (π σ : Perm F) : phase (π * σ) = phase π * phase σ := by
  simp [phase]

lemma phase_swap {i j : F} (h : i ≠ j) : phase (Equiv.swap i j) = -1 := by
  simp [phase, Perm.sign_swap h]

lemma phase_conj (π : Perm F) : conj (phase π) = phase π := by simp [phase]

lemma phase_ne (π : Perm F) : phase π ≠ 0 := by
  intro h
  have he := phase_sq π
  simp [h] at he

end LogRank.PPT.Wedge
