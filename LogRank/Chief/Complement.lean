module
public import LogRank.Chief.Factor

/-!
# Pulling an automorphism complement back to the ambient group

The only quotient-specific inputs are a splitting of automorphisms
and the compatibility of the designated outer actions with normal
quotients. Taking the trivial normal subgroup gives disjointness from
inner automorphisms.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G Q : Type} [Group G] [Group Q]

/-- Automorphisms in W cannot agree modulo a normal subgroup with
conjugation by a nonidentity element of the quotient. -/
def Outer (W : Subgroup (MulAut Q)) : Prop :=
  ∀ w ∈ W, ∀ (L : Subgroup Q) [L.Normal] (x : Q),
    (∀ y, w y * (x*y*x⁻¹)⁻¹ ∈ L) → x ∈ L

def Splits (W : Subgroup (MulAut Q)) : Prop :=
  ∀ a : MulAut Q, ∃ g : Q, ∃ w ∈ W, a = MulAut.conj g * w

def AdmitsOuter (Q : Type) [Group Q] : Prop :=
  ∃ W : Subgroup (MulAut Q), Splits W ∧ Outer W

lemma Outer.disjoint {W : Subgroup (MulAut Q)} (h : Outer W)
    (x : Q) (hx : MulAut.conj x ∈ W) : x = 1 := by
  exact mem_bot.mp (h _ hx ⊥ x fun y => by simp [MulAut.conj_apply])

lemma splits_top : Splits (⊤ : Subgroup (MulAut Q)) :=
  fun a => ⟨1,a,mem_top _,by rw [map_one,one_mul]⟩

namespace Factor
variable {M N : Subgroup G} {p : N →* Q} (h : Factor M N p)
  {W : Subgroup (MulAut Q)}

def complement (W : Subgroup (MulAut Q)) : Subgroup G := W.comap h.action

lemma base (W : Subgroup (MulAut Q)) : M ≤ h.complement W := by
  intro x hx
  let u : N := ⟨x,h.le hx⟩
  change h.action u.val ∈ W
  rw [h.inner,(h.ker u).mpr hx,map_one]
  exact W.one_mem

lemma adjust (hs : Splits W) (x : G) :
    ∃ y ∈ N, x*y ∈ h.complement W := by
  obtain ⟨q,w,hw,he⟩ := hs (h.action x)⁻¹
  obtain ⟨u,rfl⟩ := h.onto q
  refine ⟨u,u.property,?_⟩
  change h.action (x*u) ∈ W
  have h₁ : h.action (x*u)*w = 1 := by
    rw [map_mul,h.inner,mul_assoc,← he,mul_inv_cancel]
  rw [eq_inv_of_mul_eq_one_left h₁]
  exact W.inv_mem hw

lemma separate (ho : Outer W) : N ⊓ h.complement W ≤ M := by
  intro x hx
  let u : N := ⟨x,hx.1⟩
  apply (h.ker u).mp
  apply ho.disjoint
  rw [← h.inner]
  exact hx.2

lemma protect (ho : Outer W) (x : G) (hx : x ∈ h.complement W)
    (L : Subgroup Q) [L.Normal] (q : Q)
    (he : ∀ y, h.action x y * (q*y*q⁻¹)⁻¹ ∈ L) : q ∈ L :=
  ho _ hx L q he

end Factor
end LogRank.Chief
