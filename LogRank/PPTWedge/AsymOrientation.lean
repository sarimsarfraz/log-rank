module
public import LogRank.PPTWedge.AsymSpec

/-! The volume form for a distinguished triple and a family of interchangeable pairs. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Asym

variable {A B H S : Type}

abbrev Inputs (S : Type) := Three (Letters S) × (S → Two (Letters S))

def layout (z : Inputs S) : Letters S → Letters S :=
  Sum.elim (order z.1 1) (fun p => order (z.2 p.1) 1 p.2)

variable [DecidableEq S] [Fintype S]

def vec (z : Inputs S) : ℂ := volume (layout z)

lemma exists_ne (S : Type) [DecidableEq S] [Fintype S] :
    ∃ z : Inputs S, vec z ≠ 0 := by
  obtain ⟨a, π, ha⟩ := order_exists (show Function.Injective (Sum.inl : Fin 3 → Letters S)
    from Sum.inl_injective)
  have hin (s : S) : Function.Injective (fun j : Fin 2 => (Sum.inr (s,j) : Letters S)) :=
    fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
  choose b σ hb using fun s => order_exists (hin s)
  refine ⟨(a,b), volume_ne (Finite.injective_iff_surjective.mpr ?_)⟩
  rintro (i|⟨s,j⟩)
  · exact ⟨Sum.inl (π i), (congrFun ha i).symm⟩
  · exact ⟨Sum.inr (s,σ s j), (congrFun (hb s) j).symm⟩

lemma symmetric (σ : Perm S) (z : Inputs S) : vec (Site.reorder σ z) = vec z := by
  let r := Equiv.prodCongrLeft (fun _ : Fin 2 => σ)
  let e := Equiv.sumCongr (1 : Perm (Fin 3)) r
  have he : layout (Site.reorder σ z) = layout z ∘ e := by
    funext x
    cases x <;> rfl
  have hr : Perm.sign r = 1 := by
    unfold r
    rw [Perm.sign_prodCongrLeft, prod_const, card_univ,
      Fintype.card_fin, sq, Int.units_mul_self]
  have hp : phase e = 1 := by
    simp only [phase, e, Perm.sign_sumCongr, hr, map_one, one_mul, Units.val_one, Int.cast_one]
  rw [vec, vec, volume_comp _ he, hp, one_mul]

lemma symmetric_state (c : ℂ) (hc : ∑ x : Inputs S, ‖c * vec x‖ ^ 2 = 1) :
    Site.Symmetric (ket (fun x : Inputs S => c * vec x) hc) := by
  intro σ x y
  simp only [ket, vecMulVec_apply, Pi.star_apply, symmetric]

end Asym
end LogRank.PPT.Wedge
