module
public import LogRank.Marton.Chain

/-! Entropy of functions on the support and conditional subadditivity. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

/-- Reconstructing an observation on the support suffices for data processing. -/
theorem H_mono (μ : Law Ω) {F : Ω → A} {Z : Ω → B}
    (h : ∀ x y, 0 < μ x → 0 < μ y → F x = F y → Z x = Z y) :
    (μ.push Z).H ≤ (μ.push F).H := by
  rw [H,H,E_push,E_push,neg_le_neg_iff]
  refine μ.E_mono fun x hx => log_le_log (hx.trans_le (μ.le_push F x)) ?_
  rw [push_apply,push_apply]
  refine μ.E_mono fun y hy => ?_
  by_cases he : F y = F x
  · rw [ite_eq_left he,ite_eq_left (h y x hy hx he)]
  rw [ite_eq_right he]
  split <;> norm_num

theorem H_eq (μ : Law Ω) {F : Ω → A} {Z : Ω → B}
    (h : ∀ x y, 0 < μ x → 0 < μ y → (F x = F y ↔ Z x = Z y)) :
    (μ.push F).H = (μ.push Z).H :=
  le_antisymm (H_mono μ (fun x y hx hy => (h x y hx hy).mpr))
    (H_mono μ (fun x y hx hy => (h x y hx hy).mp))

theorem H_inj (μ : Law Ω) {F : Ω → A} (h : Function.Injective F) :
    (μ.push F).H = μ.H := by
  have he : μ.push id = μ := by
    apply ext_E
    exact fun f => μ.E_push id f
  exact (H_eq μ (F := F) (Z := id) (fun _ _ _ _ => h.eq_iff)).trans (congrArg H he)

theorem subadd (μ : Law Ω) (X : Ω → A) (Y : Ω → B) :
    (μ.push (fun x => (X x,Y x))).H ≤ (μ.push X).H + (μ.push Y).H := by
  rw [chain]
  exact add_le_add le_rfl (condH_le μ X Y)

theorem submod (μ : Law Ω) (F : Ω → A) (X : Ω → B) (Y : Ω → C) :
    (μ.push F).H + (μ.push (fun x => (F x,X x,Y x))).H ≤
      (μ.push (fun x => (F x,X x))).H + (μ.push (fun x => (F x,Y x))).H := by
  have h : condH μ F (fun x => (X x,Y x)) ≤ condH μ F X + condH μ F Y := by
    rw [condH_eq,condH_eq,condH_eq,← E_add]
    exact μ.E_mono fun _ _ => subadd _ X Y
  rw [chain μ F (fun x => (X x,Y x)),chain μ F X,chain μ F Y]
  linarith

theorem condH_mono (μ : Law Ω) {F : Ω → A} {Z : Ω → B}
    (h : ∀ x y, 0 < μ x → 0 < μ y → F x = F y → Z x = Z y)
    (X : Ω → C) : condH μ F X ≤ condH μ Z X := by
  have h₁ : (μ.push (fun x => (Z x,F x))).H = (μ.push F).H := by
    refine H_eq μ fun x y hx hy => ?_
    rw [Prod.mk.injEq]
    exact and_iff_right_of_imp (h x y hx hy)
  have h₂ : (μ.push (fun x => (Z x,F x,X x))).H =
      (μ.push (fun x => (F x,X x))).H := by
    refine H_eq μ fun x y hx hy => ?_
    simp only [Prod.mk.injEq]
    exact and_iff_right_of_imp (fun he => h x y hx hy he.1)
  have h₃ := submod μ Z F X
  rw [h₁,h₂,chain μ Z X,chain μ F X] at h₃
  linarith

end LogRank.Marton
