module
public import LogRank.Chief.Series
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Conjugation on a normal factor

The quotient map can take values in any chosen model Q. The ambient
group acts by automorphisms of Q. Inside the upper term this action
agrees with inner conjugation by the projected element.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G Q : Type} [Group G] [Group Q]

/-- Data of a normal pair, expressed via a surjection from the upper
subgroup to a fixed model of its quotient by the lower subgroup. -/
structure Factor (M N : Subgroup G) (p : N →* Q) : Prop where
  le : M ≤ N
  lower : M.Normal
  upper : N.Normal
  onto : Function.Surjective p
  ker : ∀ x : N, p x = 1 ↔ (x:G) ∈ M

namespace Factor

variable {M N : Subgroup G} {p : N →* Q} (h : Factor M N p)

def representative (g : G) : {f : N →* Q // p.ker ≤ f.ker} := by
  let := h.upper
  let f := p.comp (MulAut.conjNormal g : MulAut N).toMonoidHom
  refine ⟨f,?_⟩
  intro x hx
  apply (h.ker _).mpr
  exact h.lower.conj_mem _ ((h.ker _).mp hx) _

def induced (g : G) : Q →* Q := p.liftOfSurjective h.onto (h.representative g)

lemma induced_apply (g : G) (x : N) :
    h.induced g (p x) = p (@MulAut.conjNormal G _ N h.upper g x) := by
  exact p.liftOfRightInverse_comp_apply (Function.surjInv h.onto)
    (Function.rightInverse_surjInv h.onto) (h.representative g) x

lemma induced_one (q : Q) : h.induced 1 q = q := by
  obtain ⟨x,rfl⟩ := h.onto q
  rw [h.induced_apply,map_one,MulAut.one_apply]

lemma induced_mul (g g' : G) (q : Q) :
    h.induced (g*g') q = h.induced g (h.induced g' q) := by
  obtain ⟨x,rfl⟩ := h.onto q
  rw [h.induced_apply,h.induced_apply,h.induced_apply,map_mul,MulAut.mul_apply]

def action : G →* MulAut Q where
  toFun g :=
    { toFun := h.induced g
      invFun := h.induced g⁻¹
      left_inv := fun q => by rw [← h.induced_mul,inv_mul_cancel,h.induced_one]
      right_inv := fun q => by rw [← h.induced_mul,mul_inv_cancel,h.induced_one]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext h.induced_one
  map_mul' g g' := MulEquiv.ext (h.induced_mul g g')

lemma action_apply (g : G) (x : N) :
    h.action g (p x) = p ⟨g*x*g⁻¹,h.upper.conj_mem x x.property g⟩ := by
  rw [show h.action g (p x) = h.induced g (p x) from rfl,h.induced_apply]
  rfl

lemma inner (g : N) : h.action g.val = MulAut.conj (p g) := by
  let := h.upper
  apply MulEquiv.ext
  intro q
  obtain ⟨x,rfl⟩ := h.onto q
  change h.induced _ _ = _
  rw [h.induced_apply,MulAut.conjNormal_val,MulAut.conj_apply,MulAut.conj_apply,
    map_mul,map_mul,map_inv]

end Factor

namespace Series
variable {B : ℝ} (S : Series G B)

lemma factor (i : ℕ) : Factor (S.N i) (S.N (i+1)) (S.p i) :=
  ⟨S.monotone (Nat.le_succ i),S.normal i,S.normal (i+1),S.surjective i,S.ker i⟩

/-- Lower factors are either small at the residual scale or carry
an action which can be inner modulo a normal subgroup only when
that inner automorphism is given by an element of the subgroup. -/
def Protected (j : ℕ) (B' : ℝ) : Prop :=
  ∀ i < j, Sections.Small (S.Q i) B' ∨
    ∀ g ∈ S.K i, ∀ (L : Subgroup (S.Q i)) [L.Normal] (x : S.Q i),
      (∀ y, (S.factor i).action g y * (x*y*x⁻¹)⁻¹ ∈ L) → x ∈ L

end Series
end LogRank.Chief
