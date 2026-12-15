module

public import LogRank.Interaction.Clifford.Action
public import LogRank.Interaction.Orbit.Dual

/-!
# Twisting types by characters

The map to the abelian label group need not be surjective for the
action laws. Equivariance of this map transports the twisting character
by the contragredient action.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {N A : Type} [AddCommGroup N] [Fintype N] [Fintype A]

section Twist
variable {H : Type} [Group H] [Fintype H] (P : Table H A) (π : H →* Multiplicative N)

def twisted (χ : AddChar N ℂ) (a : A) : URep H (Fin (P.dim a)) where
  mat := {
    toFun h := χ (π h).toAdd • (P.rep a).mat h
    map_one' := by
      rw [map_one π,map_one (P.rep a).mat]
      exact (congrArg (· • (1 : Matrix _ _ ℂ)) (χ.map_zero_eq_one)).trans (one_smul _ _)
    map_mul' h k := by
      rw [map_mul π,map_mul (P.rep a).mat,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      exact congrArg (· • ((P.rep a).mat h * (P.rep a).mat k))
        (χ.map_add_eq_mul (π h).toAdd (π k).toAdd) }
  inv h := by
    change χ (π h⁻¹).toAdd • (P.rep a).mat h⁻¹ = (χ (π h).toAdd • (P.rep a).mat h)ᴴ
    rw [map_inv π,(P.rep a).inv,Matrix.conjTranspose_smul,Complex.star_def]
    exact congrArg (· • ((P.rep a).mat h)ᴴ) (χ.map_neg_eq_conj (π h).toAdd)

theorem chi_twisted (χ : AddChar N ℂ) (a : A) (h : H) :
    (twisted P π χ a).chi h = P.chi a h * χ (π h).toAdd := by
  change (χ (π h).toAdd • (P.rep a).mat h).trace = _
  rw [Matrix.trace_smul,smul_eq_mul,mul_comm]
  rfl

theorem unit_character (χ : AddChar N ℂ) (x : N) : χ x * conj (χ x) = 1 := by
  rw [← χ.map_neg_eq_conj,← χ.map_add_eq_mul,add_neg_cancel,χ.map_zero_eq_one]

lemma twisted_energy (χ : AddChar N ℂ) (a : A) :
    ∑ h : H, (twisted P π χ a).chi h * conj ((twisted P π χ a).chi h) =
      (Fintype.card H:ℂ) := by
  refine Eq.trans ?_ ((P.orth a a).trans (ite_eq_left rfl))
  refine sum_congr rfl fun h _ => ?_
  rw [chi_twisted,map_mul,mul_mul_mul_comm,unit_character,mul_one]

def twist (χ : AddChar N ℂ) (a : A) : A :=
  (exists_label P _ (twisted_energy P π χ a)).choose

@[simp] theorem chi_twist (χ : AddChar N ℂ) (a : A) (h : H) :
    P.chi (twist P π χ a) h = P.chi a h * χ (π h).toAdd :=
  (congrFun (exists_label P _ (twisted_energy P π χ a)).choose_spec h).trans
    (chi_twisted P π χ a h)

theorem twist_eq_iff (χ : AddChar N ℂ) (a b : A) :
    twist P π χ a = b ↔ ∀ h, P.chi a h * χ (π h).toAdd = P.chi b h := by
  simp only [← chi_twist,← funext_iff,P.chi_injective.eq_iff]

@[simp] theorem dim_twist (χ : AddChar N ℂ) (a : A) : P.dim (twist P π χ a) = P.dim a := by
  have he := chi_twist P π χ a 1
  rw [P.chi_one,P.chi_one,map_one π,
    show χ (1 : Multiplicative N).toAdd = 1 from χ.map_zero_eq_one, mul_one] at he
  exact_mod_cast he

@[simp] theorem twist_zero (a : A) : twist P π 0 a = a := by
  apply P.chi_injective
  funext h
  rw [chi_twist,AddChar.zero_apply,mul_one]

theorem twist_add (χ ψ : AddChar N ℂ) (a : A) :
    twist P π (χ+ψ) a = twist P π χ (twist P π ψ a) := by
  apply P.chi_injective
  funext h
  rw [chi_twist,chi_twist,chi_twist,AddChar.add_apply,mul_assoc,mul_comm (χ _)]

@[simp] theorem twist_neg (χ : AddChar N ℂ) (a : A) :
    twist P π (-χ) (twist P π χ a) = a := by
  rw [← twist_add,neg_add_cancel,twist_zero]

@[simp] theorem twist_neg' (χ : AddChar N ℂ) (a : A) :
    twist P π χ (twist P π (-χ) a) = a := by
  rw [← twist_add,add_neg_cancel,twist_zero]

theorem twist_injective (χ : AddChar N ℂ) : Function.Injective (twist P π χ) :=
  Function.LeftInverse.injective (g := twist P π (-χ)) (twist_neg P π χ)

def translations : Multiplicative (AddChar N ℂ) →* Equiv.Perm A where
  toFun χ := ⟨twist P π χ.toAdd,twist P π (-χ.toAdd),twist_neg P π χ.toAdd,
    twist_neg' P π χ.toAdd⟩
  map_one' := Equiv.ext (twist_zero P π)
  map_mul' χ ψ := Equiv.ext (twist_add P π χ.toAdd ψ.toAdd)

@[simp] theorem translations_apply (χ : AddChar N ℂ) (a : A) :
    translations P π (Multiplicative.ofAdd χ) a = twist P π χ a := rfl

def stabilizer (a : A) : AddSubgroup (AddChar N ℂ) where
  carrier := {χ | twist P π χ a = a}
  zero_mem' := twist_zero P π a
  add_mem' := by
    intro χ ψ hχ hψ
    change twist P π (χ+ψ) a = a
    rw [twist_add,show twist P π ψ a = a from hψ]
    exact hχ
  neg_mem' := by
    intro χ hχ
    change twist P π χ a = a at hχ
    change twist P π (-χ) a = a
    exact (congrArg (twist P π (-χ)) hχ.symm).trans (twist_neg P π χ a)

@[simp] theorem mem_stabilizer (χ : AddChar N ℂ) (a : A) :
    χ ∈ stabilizer P π a ↔ twist P π χ a = a := Iff.rfl

theorem sub_mem_stabilizer (χ ψ : AddChar N ℂ) (a : A) :
    χ - ψ ∈ stabilizer P π a ↔ twist P π χ a = twist P π ψ a := by
  rw [mem_stabilizer,sub_eq_neg_add,twist_add,← (twist_injective P π ψ).eq_iff,
    twist_neg']

end Twist

variable {G Q : Type} [Group G] [Fintype G] [Group Q] {H : Subgroup G} [H.Normal]
  (P : Table H A) (π : H →* Multiplicative N)

theorem act_twist_of (g : G) (χ ψ : AddChar N ℂ) (a : A)
    (he : ∀ h, χ (π (conjH H g⁻¹ h)).toAdd = ψ (π h).toAdd) :
    act P g (twist P π χ a) = twist P π ψ (act P g a) := by
  apply P.chi_injective
  funext h
  rw [chi_act,chi_twist,chi_twist,chi_act,he]

theorem act_twist_map (ρ : Q →* AddMonoid.End N) (q : G →* Q)
    (he : ∀ g h, (π (conjH H g h)).toAdd = ρ (q g) (π h).toAdd)
    (g : G) (χ : AddChar N ℂ) (a : A) :
    act P g (twist P π χ a) = twist P π (dualAction ρ (q g) χ) (act P g a) := by
  apply act_twist_of
  intro h
  rw [he,dualAction_apply,map_inv q]

theorem act_twist (ρ : G →* AddMonoid.End N)
    (he : ∀ g h, (π (conjH H g h)).toAdd = ρ g (π h).toAdd)
    (g : G) (χ : AddChar N ℂ) (a : A) :
    act P g (twist P π χ a) = twist P π (dualAction ρ g χ) (act P g a) :=
  act_twist_map P π ρ (MonoidHom.id G) he g χ a

end LogRank.Interaction.Clifford
