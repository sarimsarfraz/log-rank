module

public import LogRank.Interaction.Clifford.Basic

/-!
# Conjugation on the constituents of a restriction

The conjugation action transports an H-character by precomposition
with conjugation by the inverse element. It preserves multiplicities
for restrictions from G, regardless of irreducibility.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G A ι : Type} [Group G] [Fintype G] {H : Subgroup G} [H.Normal]
  [Fintype A] [Fintype ι] [DecidableEq ι] (P : Table H A) (U : URep G ι)

def conjugated (g : G) (a : A) : URep H (Fin (P.dim a)) where
  mat := (P.rep a).mat.comp (conjH H g⁻¹).toMonoidHom
  inv h := by
    change (P.rep a).mat (conjH H g⁻¹ h⁻¹) = ((P.rep a).mat (conjH H g⁻¹ h))ᴴ
    rw [map_inv,(P.rep a).inv]

lemma conjugated_energy (g : G) (a : A) :
    ∑ h : H, (conjugated P g a).chi h * conj ((conjugated P g a).chi h) =
      (Fintype.card H:ℂ) := by
  have he := Equiv.sum_comp (conjH H g⁻¹).toEquiv
    (fun h => P.chi a h * conj (P.chi a h))
  exact he.trans ((P.orth a a).trans (ite_eq_left rfl))

def act (g : G) (a : A) : A :=
  (exists_label P _ (conjugated_energy P g a)).choose

@[simp] theorem chi_act (g : G) (a : A) (h : H) :
    P.chi (act P g a) h = P.chi a (conjH H g⁻¹ h) :=
  congrFun (exists_label P _ (conjugated_energy P g a)).choose_spec h

@[simp] theorem dim_act (g : G) (a : A) : P.dim (act P g a) = P.dim a := by
  have hh := chi_act P g a 1
  rw [P.chi_one,map_one,P.chi_one] at hh
  exact_mod_cast hh

@[simp] theorem act_one (a : A) : act P 1 a = a := by
  apply P.chi_injective
  funext h
  rw [chi_act,inv_one,map_one,MulAut.one_apply]

theorem act_mul (g k : G) (a : A) : act P (g*k) a = act P g (act P k a) := by
  apply P.chi_injective
  funext h
  rw [chi_act,chi_act,chi_act,mul_inv_rev,map_mul,MulAut.mul_apply]

@[simp] theorem act_inv (g : G) (a : A) : act P g⁻¹ (act P g a) = a := by
  rw [← act_mul,inv_mul_cancel,act_one]

@[simp] theorem act_inv' (g : G) (a : A) : act P g (act P g⁻¹ a) = a := by
  rw [← act_mul,mul_inv_cancel,act_one]

@[simp] theorem act_subgroup (h : H) (a : A) : act P h a = a := by
  apply P.chi_injective
  funext x
  rw [chi_act,← H.coe_inv,conjH,MulAut.conjNormal_val,MulAut.conj_apply]
  exact (P.rep a).chi_conj _ _

def action : G →* Equiv.Perm A where
  toFun g := ⟨act P g,act P g⁻¹,act_inv P g,act_inv' P g⟩
  map_one' := Equiv.ext (act_one P)
  map_mul' g k := Equiv.ext (act_mul P g k)

@[simp] theorem action_apply (g : G) (a : A) : action P g a = act P g a := rfl

@[simp] theorem multiplicity_act (g : G) (a : A) :
    P.multiplicity (U.restrict H) (act P g a) = P.multiplicity (U.restrict H) a := by
  have he : ∑ h, (U.restrict H).chi h * conj (P.chi (act P g a) h) =
      ∑ h, (U.restrict H).chi h * conj (P.chi a h) := by
    refine Fintype.sum_equiv (conjH H g⁻¹).toEquiv _ _ fun h => ?_
    change _ = (U.restrict H).chi (conjH H g⁻¹ h) * conj (P.chi a (conjH H g⁻¹ h))
    rw [chi_act,URep.restrict_chi,URep.restrict_chi,conjH_apply,U.chi_conj]
  have hz : (Fintype.card H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Table.chi,Table.chi,URep.char_inner,URep.char_inner] at he
  exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ hz he)

@[simp] theorem mem_types_act (g : G) (a : A) :
    act P g a ∈ types P U ↔ a ∈ types P U := by
  rw [mem_types,mem_types,multiplicity_act]

def onTypes : G →* Equiv.Perm ↥(types P U) where
  toFun g := {
    toFun a := ⟨act P g a,(mem_types_act P U _ _).mpr a.property⟩
    invFun a := ⟨act P g⁻¹ a,(mem_types_act P U _ _).mpr a.property⟩
    left_inv a := Subtype.ext (act_inv P g a)
    right_inv a := Subtype.ext (act_inv' P g a) }
  map_one' := Equiv.ext fun a => Subtype.ext (act_one P a)
  map_mul' g k := Equiv.ext fun a => Subtype.ext (act_mul P g k a)

@[simp] theorem onTypes_apply (g : G) (a : ↥(types P U)) :
    (onTypes P U g a : A) = act P g a := rfl

end LogRank.Interaction.Clifford
