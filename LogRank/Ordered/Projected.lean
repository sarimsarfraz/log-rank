module
public import LogRank.Ordered.Common
public import LogRank.Ordered.Distinct

/-! Ranks of projected displacements and determinants. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable [Module ℝ E]
open TwoThirds

lemma VectorSteps.project (h : VectorSteps s m c) (L : E →ₗ[ℝ] ℝ) :
    Steps (fun i x y => L (s i x y)) m c := by
  intro i hi
  simpa only [map_sub] using (h i hi).map (fun z _ => L z)

lemma VectorSteps.scalar (h : VectorSteps s m c) (hd : size m c ≤ d)
    (hl : l ≤ m) (hr : r ≤ m) (L : E →ₗ[ℝ] ℝ) :
    Factors (fun x y => L (delta s l r x y)) (2^d) := by
  have hh := (h.project L).delta hd hl hr
  convert hh using 1
  funext x y
  simp [delta]

lemma VectorSteps.affine (h : VectorSteps s m c) (hd : size m c ≤ d)
    (hl : l ≤ m) (hr : r ≤ m) (p : Probe E) :
    Factors (fun x y => observe p (delta s l r x y)) (2^(d+1)) := by
  refine ((h.scalar hd hl hr p.1).add (Factors.const p.2)).relax ?_
  rw [pow_succ]
  have hh : 0 < 2^d := by positivity
  omega

lemma VectorSteps.detect_delta [Fintype X] [Fintype Y] (h : VectorSteps s m c)
    (hd : size m c ≤ d) (hl : l ≤ m) (hr : r ≤ m) :
    Detected (fun x y => delta s l r x y ≠ 0) (2^d) := by
  obtain ⟨L,hL⟩ := nonzero_on ℝ
    (univ.image fun xy : X × Y => delta s l r xy.1 xy.2)
  refine ⟨_,h.scalar hd hl hr L,fun x y => ⟨hL _ ?_,?_⟩⟩
  · exact mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
  · exact fun hh he => hh (he ▸ map_zero _)

def detCost (k t d : ℕ) := k.factorial * ((2^(d+1))^t)^k

theorem VectorSteps.det (h : VectorSteps s m c) (hd : size m c ≤ d)
    (hl : l ≤ r) (hr : r ≤ m) (p : Fin k → Fin t → Probe E) (τ : Times l r k) :
    Factors (fun x y => (evaluated p (record s l τ x y)).det) (detCost k t d) := by
  let F (i j : Fin k) (x : X) (y : Y) := evaluated p (record s l τ x y) i j
  have hf (i j) : Factors (F i j) ((2^(d+1))^t) := by
    have hτ := (mem_Icc.mp (τ j).property).2.trans hr
    simpa only [card_univ,Fintype.card_fin] using!
      (Factors.product univ (fun a x y => observe (p i a) (delta s l (τ j) x y))
        (fun a _ => h.affine hd (hl.trans hr) hτ (p i a)))
  let g (σ : Equiv.Perm (Fin k)) (x : X) (y : Y) :=
    ((Equiv.Perm.sign σ : ℤ):ℝ) * ∏ i, F (σ i) i x y
  have hg (σ : Equiv.Perm (Fin k)) : Factors (g σ) (((2^(d+1))^t)^k) := by
    simpa only [card_univ,Fintype.card_fin] using
      (Factors.product univ (fun i => F (σ i) i) (fun i _ => hf _ _)).scale
        ((Equiv.Perm.sign σ : ℤ):ℝ)
  simp_rw [Matrix.det_apply']
  simpa only [detCost,card_univ,Fintype.card_perm,Fintype.card_fin] using
    Factors.total univ g (fun σ _ => hg σ)

end LogRank.Ordered
