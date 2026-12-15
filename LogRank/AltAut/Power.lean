module
public import LogRank.AltAut.Down

/-! Automorphisms of finite powers of a perfect finite simple group. -/
@[expose] public section
noncomputable section
namespace LogRank.AltAut
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open Subgroup MulAction
open scoped Nat commutatorElement

variable {I A : Type} [Finite I] [Group A] [IsSimpleGroup A] [Finite A]


/-- A simple quotient of a perfect simple power must be a single
coordinate, up to an automorphism of that coordinate. -/
theorem projection (hp : _root_.commutator A = ⊤)
    (f : (I → A) →* A) (hf : Function.Surjective f) :
    ∃ i, ∃ e : MulAut A, ∀ x, f x = e (x i) := by
  obtain ⟨t,ht⟩ := exists_ne (1 : A)
  obtain ⟨y,hy⟩ := hf t
  have hx : ∃ i, ∀ x ∈ f.ker, x i = 1 := by
    by_contra hn
    have hm := normal_full hp f.ker y (fun i hi => (hn ⟨i,hi⟩).elim)
    exact ht (hy.symm.trans (MonoidHom.mem_ker.mp hm))
  obtain ⟨i,hi⟩ := hx
  let proj := f.comp (MonoidHom.mulSingle (fun _ => A) i)
  have inj : Function.Injective proj := by
    rw [← MonoidHom.ker_eq_bot_iff,eq_bot_iff]
    intro a ha
    exact mem_bot.mpr ((Pi.mulSingle_eq_same (M := fun _ => A) i a).symm.trans (hi _ ha))
  let e : MulAut A := MulEquiv.ofBijective proj (Finite.injective_iff_bijective.mp inj)
  refine ⟨i,e,fun x => ?_⟩
  obtain ⟨a,ha⟩ := e.surjective (f x)
  change f (Pi.mulSingle i a) = f x at ha
  have hm : x * (Pi.mulSingle i a)⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,ha,mul_inv_cancel]
  have he := hi _ hm
  rw [Pi.mul_apply,Pi.inv_apply,Pi.mulSingle_eq_same,mul_inv_eq_one] at he
  rw [he]
  exact ha.symm

theorem coordinate_form (hp : _root_.commutator A = ⊤) (a : MulAut (I → A)) :
    ∃ p : Perm I, ∃ e : I → MulAut A, ∀ i x, a x i = e i (x (p i)) := by
  have hh (i : I) : ∃ j, ∃ e : MulAut A, ∀ x, a x i = e (x j) := by
    let proj := (Pi.evalMonoidHom (fun _ : I => A) i).comp a.toMonoidHom
    apply projection hp proj
    intro t
    obtain ⟨x,hx⟩ := a.surjective (fun _ => t)
    exact ⟨x,congrFun hx i⟩
  choose p e he using hh
  have hs : Function.Surjective p := by
    intro i
    by_contra hn
    obtain ⟨t,ht⟩ := exists_ne (1 : A)
    have hh : a (Pi.mulSingle i t) = a 1 := by
      ext j
      rw [he,he,Pi.mulSingle_eq_of_ne (show p j ≠ i from fun h => hn ⟨j,h⟩)]
      rfl
    exact ht ((Pi.mulSingle_eq_same (M := fun _ => A) i t).symm.trans (congrFun (a.injective hh) i))
  exact ⟨Equiv.ofBijective p hs.bijective_of_finite,e,he⟩

end LogRank.AltAut
