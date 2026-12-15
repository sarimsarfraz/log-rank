module

public import LogRank.Interaction.Clifford.Twist

/-!
# The size of each twist fiber

Distinct characters of a quotient that carry a to b give distinct
one-dimensional constituents of b ⊗ a*. If the fiber is nonempty
then a and b have equal degree, so this bounds the fiber by its square.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {H A ι N : Type} [Group H] [Fintype H] [Fintype A] [Fintype ι] [DecidableEq ι]
  [AddCommGroup N] [Fintype N]

def contragredient (U : URep H ι) : URep H ι where
  mat := {
    toFun h := (U.mat h⁻¹)ᵀ
    map_one' := by simp
    map_mul' g h := by rw [mul_inv_rev,map_mul,Matrix.transpose_mul] }
  inv h := by
    change (U.mat (h⁻¹)⁻¹)ᵀ = ((U.mat h⁻¹)ᵀ)ᴴ
    rw [U.inv h⁻¹,Matrix.conjTranspose_transpose,Matrix.transpose_conjTranspose]

omit [Fintype H] in
@[simp] theorem chi_contragredient (U : URep H ι) (h : H) :
    (contragredient U).chi h = conj (U.chi h) := by
  rw [← U.chi_inv]
  exact Matrix.trace_transpose _

variable (P : Table H A) (π : H →* Multiplicative N)

theorem distinct_twists (hπ : Function.Surjective π) :
    Function.Injective (fun χ => twist P π χ P.triv) := by
  intro χ ψ h
  apply AddChar.ext
  intro z
  obtain ⟨g,hg⟩ := hπ (Multiplicative.ofAdd z)
  have he := congrArg (fun a => P.chi a g) h
  simp only [chi_twist,P.chi_triv,one_mul,hg] at he
  exact he

lemma twist_occurs {a b : A} {χ : AddChar N ℂ} (h : twist P π χ a = b) :
    twist P π χ P.triv ∈ occurs P ((P.rep b).tensor (contragredient (P.rep a))) := by
  let V := (P.rep b).tensor (contragredient (P.rep a))
  let c := twist P π χ P.triv
  have hpair : ∑ g, V.chi g * conj (P.chi c g) = (Fintype.card H:ℂ) := by
    refine Eq.trans ?_ ((P.orth a a).trans (ite_eq_left rfl))
    refine sum_congr rfl fun g _ => ?_
    have he : P.chi b g = P.chi a g * χ (π g).toAdd :=
      ((twist_eq_iff P π χ a b).mp h g).symm
    rw [show V.chi g = P.chi b g * conj (P.chi a g) from
      (URep.chi_tensor _ _ _).trans (congrArg (P.chi b g * ·) (chi_contragredient _ _)),
      he,show P.chi c g = χ (π g).toAdd by simp [c]]
    rw [mul_right_comm (P.chi a g),mul_assoc,unit_character,mul_one]
  have hne : (Fintype.card H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Table.chi,URep.char_inner] at hpair
  change c ∈ occurs P V
  rw [mem_occurs,Table.multiplicity]
  have he : Module.finrank ℂ (V.inter (P.rep c)) = 1 := by
    exact_mod_cast mul_left_cancel₀ hne (hpair.trans (mul_one _).symm)
  rw [he]
  exact Nat.one_pos

theorem twist_fiber_le (hπ : Function.Surjective π) (a b : A) :
    (univ.filter fun χ : AddChar N ℂ => twist P π χ a = b).card ≤ (P.dim a)^2 := by
  let s := univ.filter fun χ : AddChar N ℂ => twist P π χ a = b
  let V := (P.rep b).tensor (contragredient (P.rep a))
  have he : s.card ≤ (occurs P V).card := card_le_card_of_injOn
    (fun χ => twist P π χ P.triv)
    (fun _ h => twist_occurs P π (mem_filter.mp h).2)
    (distinct_twists P π hπ).injOn
  rcases s.eq_empty_or_nonempty with hs | ⟨χ,hχ⟩
  · change s.card ≤ _
    simp [hs]
  have hd : P.dim b = P.dim a := by
    rw [← (mem_filter.mp hχ).2,dim_twist]
  refine he.trans ((occurs_card P V).trans ?_)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hd,sq]

theorem stabilizer_card_le (hπ : Function.Surjective π) (a b : A) :
    (univ.filter fun χ : AddChar N ℂ =>
      ∀ h, P.chi a h * χ (π h).toAdd = P.chi b h).card ≤ (P.dim a)^2 := by
  simpa only [twist_eq_iff] using twist_fiber_le P π hπ a b

theorem card_stabilizer (hπ : Function.Surjective π) (a : A) :
    Nat.card (stabilizer P π a) ≤ (P.dim a)^2 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simpa only [mem_stabilizer] using twist_fiber_le P π hπ a a

end LogRank.Interaction.Clifford
