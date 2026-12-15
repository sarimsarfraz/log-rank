module
public import LogRank.PPTWedge.Basis

/-! The signed volume form in a product of exterior bases. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {S F H : Type} [Fintype S] [Fintype F] [Fintype H]
  [DecidableEq S] [DecidableEq F] [DecidableEq H]

def volume (x : H → H) : ℂ :=
  if h : Function.Bijective x then phase (Equiv.ofBijective x h) else 0

lemma volume_zero {x : H → H} (hx : ¬Function.Injective x) : volume x = 0 :=
  dite_eq_right (fun h => hx h.1)

lemma volume_ne {x : H → H} (hx : Function.Injective x) : volume x ≠ 0 := by
  rw [volume, dite_eq_left (Finite.injective_iff_bijective.mp hx)]
  exact phase_ne _

lemma volume_comp {x y : H → H} (π : Perm H) (he : y = x ∘ π) :
    volume y = phase π * volume x := by
  subst y
  by_cases h : Function.Bijective x
  · rw [volume, volume, dite_eq_left h, dite_eq_left (h.comp π.bijective)]
    have he : Equiv.ofBijective (x ∘ π) (h.comp π.bijective) = Equiv.ofBijective x h * π :=
      Equiv.ext fun _ => rfl
    rw [he, phase_mul, mul_comm]
  · have hx : ¬Function.Bijective (x ∘ π) := by
      intro hy
      exact h (by simpa [Function.comp_assoc] using hy.comp π.symm.bijective)
    rw [volume, volume, dite_eq_right h, dite_eq_right hx, mul_zero]

abbrev Cells (S F : Type) [Fintype F] := Space F (S × F)

def orientation (b : S → Cells S F) : ℂ :=
  volume (fun p => order (b p.1) 1 p.2)

def block (s : S) : Cells S F :=
  ⟨univ.image (fun i => (s, i)), by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_univ]⟩

omit [Fintype S] in
lemma block_first (s : S) (i : F) : (order (block s) 1 i).1 = s := by
  have h := order_mem (block s) 1 i
  obtain ⟨j, _, hj⟩ := mem_image.mp h
  exact (congrArg Prod.fst hj).symm

lemma orientation_ne : orientation (block (S := S) (F := F)) ≠ 0 := by
  apply volume_ne
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hij := congrArg Prod.fst he
  simp only [block_first] at hij
  subst j
  exact Prod.ext rfl (order_injective _ _ he)

lemma orientation_perm (σ : Perm S) (b : S → Cells S F) :
    orientation (b ∘ σ) = phase (Equiv.prodCongrLeft (fun _ : F => σ)) * orientation b :=
  volume_comp _ rfl

lemma orientation_even (h : Even (Fintype.card F)) (σ : Perm S) (b : S → Cells S F) :
    orientation (b ∘ σ) = orientation b := by
  obtain ⟨n, hn⟩ := h
  have he : Perm.sign (Equiv.prodCongrLeft (fun _ : F => σ)) = 1 := by
    rw [Perm.sign_prodCongrLeft, prod_const, card_univ, hn, ← two_mul, pow_mul, sq,
      Int.units_mul_self, one_pow]
  rw [orientation_perm, phase, he]
  simp

end LogRank.PPT.Wedge
