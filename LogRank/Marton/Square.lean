module
public import LogRank.Marton.Copy

/-! A submodularity estimate for the crossed sum in a random parallelogram. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem cross_eq (hb : ∀ x : G, x+x = 0) {a b c d : G} (h : a+b = c+d) :
    a+d = c+b := by
  calc
    _ = a+b+(b+d) := by rw [← add_assoc,add_assoc a b b,hb,add_zero]
    _ = c+d+(b+d) := by rw [h]
    _ = _ := by rw [add_comm b d,← add_assoc,add_assoc c d d,hb,add_zero]

theorem cross_bound (μ : Law Ω) (S : Ω → A) (X Y D : Ω → G)
    (h : ∀ x, 0 < μ x → D x = X x + Y x) :
    (μ.push S).H + (μ.push (fun x => ((S x,D x),X x))).H ≤
      (μ.push (fun x => (S x,X x))).H + (μ.push (fun x => (S x,Y x))).H := by
  refine le_trans (add_le_add le_rfl (H_mono μ ?_)) (submod μ S X Y)
  intro x y hx hy he
  simp only [Prod.mk.injEq] at he ⊢
  rw [h x hx,h y hy,he.2.1,he.2.2,he.1]
  simp

/-- The crossed sum is determined by either diagonal pair, while the
first row and that sum determine the other column entry. -/
theorem square (hb : ∀ x : G, x+x = 0) (μ : Law Ω) (S : Ω → A)
    (X Y U V : Ω → G) (h : ∀ x, 0 < μ x → X x + Y x = U x + V x) :
    condH μ (fun x => (S x,X x+Y x)) (fun x => X x+V x) +
        (μ.push (fun x => ((S x,X x+Y x),X x,V x))).H ≤
      (μ.push (fun x => (S x,X x))).H + (μ.push (fun x => (S x,Y x))).H +
        (μ.push (fun x => (S x,U x))).H + (μ.push (fun x => (S x,V x))).H -
          3 * (μ.push S).H := by
  let D := fun x => X x+V x
  have h₁ := cross_bound μ S X V D (fun _ _ => rfl)
  have h₂ := cross_bound μ S Y U D (fun x hx => (cross_eq hb (h x hx)).trans (add_comm _ _))
  have h₃ := submod μ (fun x => (S x,D x)) X Y
  have h₄ : (μ.push (fun x => ((S x,X x+Y x),X x,V x))).H ≤
      (μ.push (fun x => ((S x,D x),X x,Y x))).H := by
    refine H_mono μ fun x y _ _ he => ?_
    simp only [Prod.mk.injEq,D] at he ⊢
    have hv := add_left_cancel (he.2.1 ▸ he.1.2 : X y + V x = X y + V y)
    simp only [he.1.1,he.2.1,he.2.2,hv,and_self]
  have h₅ : condH μ (fun x => (S x,X x+Y x)) D ≤ condH μ S D :=
    condH_mono μ (fun _ _ _ _ he => (Prod.mk.inj he).1) D
  have h₆ := chain μ S D
  change condH μ (fun x => (S x,X x+Y x)) D + _ ≤ _
  linarith

omit [Fintype A] in
theorem copies_mixed (μ : Law Ω) (F : Ω → A) (S : Ω → B)
    (h : ∀ x y, F x = F y → S x = S y) (X : Ω → C) :
    ((copies μ F).push (fun t => (S t.1,X t.2))).H = (μ.push (fun x => (S x,X x))).H := by
  refine Eq.trans ?_ (congrArg H (copies_snd μ F (fun x => (S x,X x))))
  refine H_eq _ fun x y hx hy => ?_
  rw [h _ _ (copies_pos μ F hx).2.2,h _ _ (copies_pos μ F hy).2.2]

/-- Conditional entropic Balog–Szemerédi–Gowers. Only two
conditionally independent copies of the original sample are needed. -/
theorem bsg (hb : ∀ x : G, x+x = 0) (μ : Law Ω) (S : Ω → A) (X Y : Ω → G)
    (F : Ω → B) (he : ∀ x y, F x = F y ↔ (S x,X x+Y x) = (S y,X y+Y y)) :
    μ.E (fun x => ((posterior μ F x).push X ⊛ (posterior μ F x).push Y).H) +
      ((μ.push F).H + (condH μ F X + condH μ F Y)) ≤
      2 * ((μ.push (fun x => (S x,X x))).H + (μ.push (fun x => (S x,Y x))).H) -
        3 * (μ.push S).H := by
  let ν := copies μ F
  have hS : ∀ x y, F x = F y → S x = S y :=
    fun x y h => (Prod.mk.inj ((he x y).mp h)).1
  have h := square hb ν (fun x => S x.1) (fun x => X x.1) (fun x => Y x.1)
    (fun x => X x.2) (fun x => Y x.2) (fun x hx =>
      (Prod.mk.inj ((he _ _).mp (copies_pos μ F hx).2.2.symm)).2)
  have h₁ : condH ν (fun x => F x.1) (fun x => X x.1+Y x.2) ≤
      condH ν (fun x => (S x.1,X x.1+Y x.1)) (fun x => X x.1+Y x.2) :=
    condH_mono ν (fun _ _ _ _ => (he _ _).mp) _
  have h₂ : (ν.push (fun x => (F x.1,X x.1,Y x.2))).H =
      (ν.push (fun x => ((S x.1,X x.1+Y x.1),X x.1,Y x.2))).H := by
    refine H_eq ν fun x y _ _ => ?_
    simp only [Prod.mk.injEq,he]
  rw [← h₂,copies_pair μ F X Y,copies_fst μ F (fun x => (S x,X x)),
    copies_fst μ F (fun x => (S x,Y x)),copies_mixed μ F S hS X,
    copies_mixed μ F S hS Y,copies_fst μ F S] at h
  rw [copies_sum μ F X Y] at h₁
  linarith

end LogRank.Marton
