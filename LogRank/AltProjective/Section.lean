module

public import LogRank.AltProjective.Central

/-!
# Local sections and translation compatibility
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

variable {E A : Type} [Group E] [Group A] {π : E →* A} {H J : Subgroup A}

/-- Pick a preimage in the canonical subgroup whenever such a preimage exists. -/
def pick (π : E →* A) (H : Subgroup A) (x : A) : E :=
  if h : ∃ y ∈ derived π H, π y = x then h.choose else 1

lemma Cover.pick_spec (c : Cover π) (hp : ⁅H,H⁆ = H) {x : A} (hx : x ∈ H) :
    pick π H x ∈ derived π H ∧ π (pick π H x) = x := by
  have h := c.above hp hx
  rw [pick, dite_eq_left h]
  exact h.choose_spec

lemma Cover.pick_mul (c : Cover π) (hp : ⁅H,H⁆ = H) (h : Clean π H)
    {x y : A} (hx : x ∈ H) (hy : y ∈ H) :
    pick π H (x*y) = pick π H x * pick π H y := by
  obtain ⟨hm,he⟩ := c.pick_spec hp (H.mul_mem hx hy)
  obtain ⟨hm₁,he₁⟩ := c.pick_spec hp hx
  obtain ⟨hm₂,he₂⟩ := c.pick_spec hp hy
  exact h.eq hm (mul_mem hm₁ hm₂) (by rw [map_mul,he,he₁,he₂])

lemma Cover.pick_mem (c : Cover π) (hp : ⁅H,H⁆ = H) (h : Clean π H)
    (hj : J ≤ H) (hj' : ⁅J,J⁆ = J) {x : A} (hx : x ∈ J) :
    pick π H x ∈ derived π J := by
  obtain ⟨hm,he⟩ := c.pick_spec hp (hj hx)
  obtain ⟨hm',he'⟩ := c.pick_spec hj' hx
  rw [h.eq hm (derived_mono π hj hm') (he.trans he'.symm)]
  exact hm'

lemma Cover.split (c : Cover π) (hp : ⁅(⊤ : Subgroup A),(⊤ : Subgroup A)⁆ = ⊤) (h : Clean π ⊤) :
    ∃ F : A →* E, (∀ x, π (F x) = x) ∧ ∀ x, F x ∈ derived π ⊤ := by
  have hm := c.pick_spec hp (mem_top 1)
  let F : A →* E :=
    { toFun := pick π ⊤
      map_one' := h.eq hm.1 (one_mem _) (hm.2.trans (map_one π).symm)
      map_mul' := fun x y => c.pick_mul hp h (mem_top x) (mem_top y) }
  exact ⟨F, fun x => (c.pick_spec hp (mem_top x)).2, fun x => (c.pick_spec hp (mem_top x)).1⟩

/-- The subgroup of left translations on which the function transforms by
left multiplication by a fixed element. -/
def compatible (H : Subgroup A) (f : A → E) : Subgroup A where
  carrier := {x | x ∈ H ∧ ∃ z, ∀ y ∈ H, f (x*y) = z * f y}
  one_mem' := ⟨H.one_mem,1,by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,z,hz⟩ ⟨hy,w,hw⟩
    refine ⟨H.mul_mem hx hy,z*w,fun a ha => ?_⟩
    rw [mul_assoc,hz _ (H.mul_mem hy ha),hw _ ha,mul_assoc]
  inv_mem' := by
    rintro x ⟨hx,z,hz⟩
    refine ⟨H.inv_mem hx,z⁻¹,fun a ha => ?_⟩
    have he := hz _ (H.mul_mem (H.inv_mem hx) ha)
    rw [mul_inv_cancel_left] at he
    rw [he,inv_mul_cancel_left]

lemma Cover.clean_of_compatible (c : Cover π) (f : A → E)
    (he : ∀ x ∈ H, π (f x) = x) (hh : H ≤ compatible H f) : Clean π H := by
  refine c.clean_of_lift (fun x => f x * (f 1)⁻¹) (fun x hx => ?_) (fun x hx y hy => ?_)
  · rw [map_mul,map_inv,he x hx,he 1 H.one_mem,inv_one,mul_one]
  · obtain ⟨z,hz⟩ := (hh hx).2
    have hf := hz 1 H.one_mem
    rw [mul_one] at hf
    rw [hz y hy,hf,mul_inv_cancel_right,mul_assoc]

end LogRank.AltProjective
