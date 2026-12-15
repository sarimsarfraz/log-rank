module

public import LogRank.AltProjective.Basic

/-!
# Derived subgroups in central extensions
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

variable {E A : Type} [Group E] [Group A] {π : E →* A} {H J : Subgroup A}

/-- A central extension of abstract groups. -/
structure Cover (π : E →* A) : Prop where
  onto : Function.Surjective π
  central : π.ker ≤ center E

/-- In a central extension the preimage of a perfect group has a canonical
perfect subgroup mapping onto that group. -/
def derived (π : E →* A) (H : Subgroup A) : Subgroup E := ⁅H.comap π,H.comap π⁆

lemma derived_le (π : E →* A) (H : Subgroup A) : derived π H ≤ H.comap π :=
  le_normalizer_iff_commutator_le_right.mp le_normalizer

lemma derived_mono (π : E →* A) (h : H ≤ J) : derived π H ≤ derived π J :=
  commutator_mono (comap_mono h) (comap_mono h)

lemma Cover.derived_map (c : Cover π) (hp : ⁅H,H⁆ = H) : (derived π H).map π = H := by
  rw [derived,map_commutator,map_comap_eq_self_of_surjective c.onto,hp]

lemma Cover.above (c : Cover π) (hp : ⁅H,H⁆ = H) {x : A} (hx : x ∈ H) :
    ∃ y ∈ derived π H, π y = x := by
  rw [← Subgroup.mem_map, c.derived_map hp]
  exact hx

lemma Cover.same_left (c : Cover π) {x y : E} (h : π x = π y) (z : E) :
    ⁅x,z⁆ = ⁅y,z⁆ := by
  have hc : Commute z (x⁻¹ * y) :=
    mem_center_iff.mp (c.central (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,h,inv_mul_cancel]))) z
  calc
    ⁅x,z⁆ = ⁅x * (x⁻¹ * y),z⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul, hc.symm.commutator_eq]
      simp
    _ = ⁅y,z⁆ := by rw [mul_inv_cancel_left]

lemma Cover.same (c : Cover π) {x y z w : E} (h : π x = π y) (k : π z = π w) :
    ⁅x,z⁆ = ⁅y,w⁆ := by
  rw [c.same_left h, ← commutatorElement_inv, c.same_left k, commutatorElement_inv]

lemma Cover.perfect (c : Cover π) (hp : ⁅H,H⁆ = H) :
    ⁅derived π H,derived π H⁆ = derived π H := by
  refine le_antisymm (le_normalizer_iff_commutator_le_right.mp le_normalizer)
    (commutator_le.mpr ?_)
  intro x hx y hy
  obtain ⟨x',hx',he⟩ := c.above hp (show π x ∈ H from hx)
  obtain ⟨y',hy',hf⟩ := c.above hp (show π y ∈ H from hy)
  rw [c.same he.symm hf.symm]
  exact commutator_mem_commutator hx' hy'

lemma Cover.commute (c : Cover π) (hc : H ≤ centralizer (J : Set A)) :
    derived π H ≤ centralizer (derived π J : Set E) := by
  have h₁ : ⁅H.comap π,J.comap π⁆ ≤ π.ker := by
    rw [← Subgroup.map_eq_bot_iff, map_commutator, map_comap_eq_self_of_surjective c.onto,
      map_comap_eq_self_of_surjective c.onto, commutator_eq_bot_iff_le_centralizer]
    exact hc
  have h₂ : ⁅⁅H.comap π,J.comap π⁆,H.comap π⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr ((h₁.trans c.central).trans (center_le_centralizer _))
  have h₃ : ⁅⁅J.comap π,H.comap π⁆,H.comap π⁆ = ⊥ := by rw [commutator_comm (J.comap π),h₂]
  exact (commutator_eq_bot_iff_le_centralizer.mp
    (commutator_commutator_eq_bot_of_rotate h₂ h₃)).trans (centralizer_le (derived_le π J))

/-- The obstruction to a splitting over a perfect subgroup is the kernel
inside its canonical derived lift. -/
def Clean (π : E →* A) (H : Subgroup A) : Prop :=
  ∀ x ∈ derived π H, π x = 1 → x = 1

lemma Clean.mono (h : Clean π H) (hj : J ≤ H) : Clean π J :=
  fun x hx => h x (derived_mono π hj hx)

lemma Clean.eq (h : Clean π H) {x y : E} (hx : x ∈ derived π H) (hy : y ∈ derived π H)
    (he : π x = π y) : x = y := by
  apply inv_mul_eq_one.mp
  exact h _ (mul_mem (inv_mem hx) hy) (by rw [map_mul,map_inv,he,inv_mul_cancel])

lemma Cover.clean_of_lift (c : Cover π) (f : A → E)
    (he : ∀ x ∈ H, π (f x) = x) (hm : ∀ x ∈ H, ∀ y ∈ H, f (x*y) = f x * f y) :
    Clean π H := by
  have h₁ : f 1 = 1 := by
    have hh := hm 1 H.one_mem 1 H.one_mem
    rw [one_mul] at hh
    exact mul_left_cancel ((mul_one _).trans hh).symm
  let F : H →* E :=
    { toFun := fun x => f x
      map_one' := h₁
      map_mul' := fun x y => hm _ x.property _ y.property }
  have ht : derived π H ≤ F.range := by
    refine commutator_le.mpr fun x hx y hy => ?_
    let u : H := ⟨π x,hx⟩
    let v : H := ⟨π y,hy⟩
    exact ⟨⁅u,v⁆, (map_commutatorElement F u v).trans (c.same (he _ hx) (he _ hy))⟩
  intro x hx h
  obtain ⟨y, rfl⟩ := ht hx
  rw [show π (F y) = y from he y y.property] at h
  rw [show y = 1 from Subtype.ext h, map_one]

end LogRank.AltProjective
