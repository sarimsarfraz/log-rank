module
public import LogRank.Marton.Chain
public import LogRank.Entropy.Forecast

/-! Ruzsa distance with a reference penalty and conditional competitors. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Entropic Ruzsa distance for a group of exponent two. -/
def d (x y : Law G) := (x ⊛ y).H - (x.H+y.H)/2

def score (p x y : Law G) := 10*d x y + d p x + d p y

def Optimal (p x y : Law G) : Prop := ∀ u v, score p x y ≤ score p u v

theorem d_nn (x y : Law G) : 0 ≤ d x y := by
  have h := y.H_conv_ge x
  rw [conv_comm] at h
  unfold d
  linarith [x.H_conv_ge y]

theorem d_conv (p x y : Law G) : d p (x ⊛ y) ≤ d p x + ((x ⊛ y).H-x.H)/2 := by
  have h := H_conv_increment y x p
  rw [conv_comm y (x ⊛ p),conv_comm x p,conv_assoc,conv_comm y x] at h
  unfold d
  linarith

theorem d_conv_two (p x y : Law G) :
    2*d p (x ⊛ y) ≤ d p x + d p y + d x y := by
  have h₁ := d_conv p x y
  have h₂ := d_conv p y x
  rw [conv_comm y x] at h₂
  unfold d at *
  linarith

theorem mean_div (μ : Law Ω) (f : Ω → ℝ) (c : ℝ) :
    μ.E (fun x => f x/c) = μ.E f/c := by
  simp only [E,sum_div,mul_div_assoc]

omit [Fintype A] in
theorem d_fiber (p : Law G) (μ : Law Ω) (F : Ω → A) (X : Ω → G) :
    μ.E (fun t => d p ((posterior μ F t).push X)) ≤
      d p (μ.push X) + ((μ.push X).H - condH μ F X)/2 := by
  have he : μ.bind (fun x => p ⊛ (posterior μ F x).push X) = p ⊛ μ.push X := by
    apply ext_E
    intro f
    simp only [E_bind,conv_comm p,E_conv,E_push,E_posterior]
  have h := H_bind_ge μ (fun x => p ⊛ (posterior μ F x).push X)
  rw [he] at h
  simp only [d,E_sub,mean_div,E_add,E_const,condH_eq]
  linarith

variable {p x y : Law G}

omit [Fintype A] in
theorem Optimal.test (ho : Optimal p x y) (μ : Law Ω) (F : Ω → A) (X Y : Ω → G) :
    score p x y ≤
      10*(μ.E (fun t => ((posterior μ F t).push X ⊛ (posterior μ F t).push Y).H) -
        (condH μ F X + condH μ F Y)/2) +
      d p (μ.push X) + d p (μ.push Y) +
      ((μ.push X).H+(μ.push Y).H-condH μ F X-condH μ F Y)/2 := by
  have h : score p x y ≤ μ.E (fun t =>
      score p ((posterior μ F t).push X) ((posterior μ F t).push Y)) :=
    μ.le_E_of_forall_le fun t _ => ho _ _
  have he : μ.E (fun t => d ((posterior μ F t).push X) ((posterior μ F t).push Y)) =
      μ.E (fun t => ((posterior μ F t).push X ⊛ (posterior μ F t).push Y).H) -
        (condH μ F X + condH μ F Y)/2 := by
    simp only [d,E_sub,mean_div,E_add,condH_eq]
  rw [show (fun t => score p ((posterior μ F t).push X) ((posterior μ F t).push Y)) =
      fun t => 10*d ((posterior μ F t).push X) ((posterior μ F t).push Y) +
        d p ((posterior μ F t).push X) + d p ((posterior μ F t).push Y) from rfl,
      E_add,E_add,E_mul_left,he] at h
  linarith only [h,d_fiber p μ F X,d_fiber p μ F Y]

end LogRank.Marton
