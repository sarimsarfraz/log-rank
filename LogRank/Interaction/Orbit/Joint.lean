module
public import LogRank.Interaction.Orbit.Transport

/-! Building transport witnesses from expectations or joint laws. -/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Heat Finset Real
open scoped Classical

variable {Q V Ω : Type} [Group Q] [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype Ω]
    (ρ : Q →* AddMonoid.End V) (P R : Law V) (x z : V)
    (μ : Law Ω) (g : Ω → Q) (a b : Ω → V)

namespace Transport

omit [AddCommGroup V] in
theorem posterior_of_E {B : Type} (X : Ω → B)
    (h : ∀ f : B → V → ℝ,
      μ.E (fun w => f (X w) (a w)) = μ.E (fun w => P.E (f (X w)))) :
    ∀ w, 0 < μ w → (posterior μ X w).push a = P := by
  intro w hw
  apply ext_E
  intro f
  rw [E_push,posterior,E_condition _ _ (fiber_pos μ X hw),
    h (fun y v => if y = X w then f v else 0),div_eq_iff (fiber_pos μ X hw).ne',
    prob_E,← E_mul_left]
  refine μ.E_congr fun t _ => ?_
  by_cases ht : X t = X w <;> simp [ht]

omit [AddCommGroup V] in
theorem posterior_eq_of_E {B : Type} (X : Ω → B)
    (h : ∀ f : B → V → ℝ,
      μ.E (fun w => f (X w) (a w)) = μ.E (fun w => f (X w) (b w))) :
    ∀ w, 0 < μ w → (posterior μ X w).push a = (posterior μ X w).push b := by
  intro w hw
  apply ext_E
  intro f
  rw [E_push,E_push,posterior,E_condition _ _ (fiber_pos μ X hw),
    E_condition _ _ (fiber_pos μ X hw),h (fun y v => if y = X w then f v else 0)]

omit [AddCommGroup V] in
theorem E_of_joint {B : Type} [Fintype B] (X : Ω → B)
    (h : μ.push (fun w => (X w,a w)) = (μ.push X).joint (fun _ => P)) :
    ∀ f : B → V → ℝ,
      μ.E (fun w => f (X w) (a w)) = μ.E (fun w => P.E (f (X w))) := by
  intro f
  rw [← E_push μ (fun w => (X w,a w)) (fun p => f p.1 p.2),h,E_joint,E_push]

theorem of_E (hg : μ.push g = uniform Q)
    (hstep : ∀ w, 0 < μ w → ρ (g w) z - ρ (g w) x = b w - a w)
    (ha : ∀ f : V → V → ℝ, μ.E (fun w => f (ρ (g w) x) (a w)) =
      μ.E (fun w => P.E (f (ρ (g w) x))))
    (hb : ∀ f : V → V → ℝ, μ.E (fun w => f (ρ (g w) x) (b w)) =
      μ.E (fun w => R.E (f (ρ (g w) x))))
    (ha' : ∀ f : V → V → ℝ, μ.E (fun w => f (ρ (g w) z) (a w)) =
      μ.E (fun w => P.E (f (ρ (g w) z))))
    (hb' : ∀ f : V → V → ℝ, μ.E (fun w => f (ρ (g w) z) (b w)) =
      μ.E (fun w => R.E (f (ρ (g w) z)))) : Transport ρ P R x z :=
  ⟨Ω,_,μ,g,a,b,hg,hstep,posterior_of_E P μ a _ ha,posterior_of_E R μ b _ hb,
    posterior_of_E P μ a _ ha',posterior_of_E R μ b _ hb'⟩

theorem of_joint (hg : μ.push g = uniform Q)
    (hstep : ∀ w, 0 < μ w → ρ (g w) z - ρ (g w) x = b w - a w)
    (ha : μ.push (fun w => (ρ (g w) x,a w)) =
      (μ.push (fun w => ρ (g w) x)).joint (fun _ => P))
    (hb : μ.push (fun w => (ρ (g w) x,b w)) =
      (μ.push (fun w => ρ (g w) x)).joint (fun _ => R))
    (ha' : μ.push (fun w => (ρ (g w) z,a w)) =
      (μ.push (fun w => ρ (g w) z)).joint (fun _ => P))
    (hb' : μ.push (fun w => (ρ (g w) z,b w)) =
      (μ.push (fun w => ρ (g w) z)).joint (fun _ => R)) : Transport ρ P R x z :=
  of_E ρ P R x z μ g a b hg hstep (E_of_joint P μ a _ ha) (E_of_joint R μ b _ hb)
    (E_of_joint P μ a _ ha') (E_of_joint R μ b _ hb')

end Transport
end LogRank.Interaction
