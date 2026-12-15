module
public import LogRank.AltAut.Power

/-! The subgroup of factor permutations with prescribed local automorphisms. -/
@[expose] public section
noncomputable section
namespace LogRank.AltAut
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open Subgroup MulAction
open scoped Nat commutatorElement

variable {I A : Type} [Group A]


def permuted (C : Subgroup (MulAut A)) (I : Type) : Subgroup (MulAut (I → A)) where
  carrier := {w | ∃ p : Perm I, ∀ i, ∃ e ∈ C, ∀ x, w x i = e (x (p i))}
  one_mem' := ⟨1, fun _ => ⟨1,one_mem _,fun _ => rfl⟩⟩
  mul_mem' := by
    rintro w w' ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨q*p,fun i => ?_⟩
    obtain ⟨e,he,he'⟩ := hp i
    obtain ⟨f,hf,hf'⟩ := hq (p i)
    exact ⟨e*f,C.mul_mem he hf,fun x => by rw [MulAut.mul_apply,he',hf']; rfl⟩
  inv_mem' := by
    rintro w ⟨p,hp⟩
    refine ⟨p⁻¹,fun i => ?_⟩
    obtain ⟨e,he,he'⟩ := hp (p⁻¹ i)
    refine ⟨e⁻¹,C.inv_mem he,fun x => ?_⟩
    have hi := he' (w⁻¹ x)
    rw [MulAut.apply_inv_self,show p (p⁻¹ i) = i from p.apply_symm_apply i] at hi
    rw [hi,MulAut.inv_apply_self]

theorem single [DecidableEq I] {C : Subgroup (MulAut A)} {w : MulAut (I → A)}
    (hw : w ∈ permuted C I) (i : I) :
    ∃ j, ∃ e ∈ C, ∀ t : A, w (Pi.mulSingle i t) = Pi.mulSingle j (e t) := by
  obtain ⟨p,hp⟩ := hw
  obtain ⟨e,he,he'⟩ := hp (p⁻¹ i)
  refine ⟨p⁻¹ i,e,he,fun t => ?_⟩
  ext j
  by_cases hj : j = p⁻¹ i
  · subst j
    rw [he',show p (p⁻¹ i) = i from p.apply_symm_apply i,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  obtain ⟨f,_,hf⟩ := hp j
  have hn : p j ≠ i := fun h => hj (by rw [← h,show p⁻¹ (p j) = j from p.symm_apply_apply j])
  rw [hf,Pi.mulSingle_eq_of_ne hn,Pi.mulSingle_eq_of_ne hj,map_one]

variable [Finite I] [IsSimpleGroup A]

theorem permuted_split [Finite A] (hp : _root_.commutator A = ⊤)
    {C : Subgroup (MulAut A)}
    (hs : ∀ a : MulAut A, ∃ g : A, ∃ e ∈ C, a = MulAut.conj g * e)
    (a : MulAut (I → A)) : ∃ g, ∃ w ∈ permuted C I, a = MulAut.conj g * w := by
  obtain ⟨p,e,he⟩ := coordinate_form hp a
  choose g f hf hf' using fun i => hs (e i)
  refine ⟨g,(MulAut.conj g)⁻¹ * a,⟨p,fun i => ⟨f i,hf i,fun x => ?_⟩⟩,
    (mul_inv_cancel_left _ _).symm⟩
  rw [MulAut.mul_apply,← map_inv,MulAut.conj_apply,Pi.mul_apply,Pi.mul_apply,
    Pi.inv_apply,Pi.inv_apply,Pi.inv_apply,he,hf',MulAut.mul_apply,MulAut.conj_apply]
  group

/-- When the local subgroup meets no nontrivial conjugation, its
permuted power is disjoint from inner automorphisms on every quotient. -/
theorem permuted_quotient (hp : _root_.commutator A = ⊤)
    {C : Subgroup (MulAut A)} (hd : ∀ g : A, MulAut.conj g ∈ C → g = 1)
    {w : MulAut (I → A)} (hw : w ∈ permuted C I) (K : Subgroup (I → A)) [K.Normal]
    (g : I → A) (he : ∀ x, w x * (g*x*g⁻¹)⁻¹ ∈ K) : g ∈ K := by
  obtain ⟨p,hp'⟩ := hw
  refine normal_full hp K g fun i hi => ?_
  obtain ⟨e,he',heq⟩ := hp' i
  have hm (x : I → A) : e (x (p i)) = g i * x i * (g i)⁻¹ := by
    have hx := hi _ (he x)
    rw [Pi.mul_apply,Pi.inv_apply,mul_inv_eq_one,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,
      heq] at hx
    exact hx
  have hcg : MulAut.conj (g i) = e := by
    exact MulEquiv.ext fun t => (hm (fun _ => t)).symm
  exact hd _ (hcg.symm ▸ he')

end LogRank.AltAut
