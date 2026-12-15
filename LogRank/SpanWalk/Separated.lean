module
public import LogRank.SpanWalk.Cost

/-! Rank-one increments with separate bounds on the two spans. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


variable {s : ℕ → X → Y → ℝ}

theorem width_le_of_factors
    (h : Factors (fun (i : Fin m) (z : X × Y) => delta s i (i.val+1) z.1 z.2) q) :
    width s m ≤ q := by
  obtain ⟨I,iI,hi,A,B,he⟩ := h
  let g (i : I) (x : X) (y : Y) := B i (x,y)
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range g)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  refine le_trans (Submodule.finrank_mono ?_) ((span_card g).trans hi)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨fun j => A j i,?_⟩
  funext x y
  simpa only [g,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,delta] using (he i (x,y)).symm

theorem separated_width {a : Fin m → X → ℝ} {b : Fin m → Y → ℝ}
    (ha : Factors a p) (hb : Factors b q)
    (he : ∀ (i : Fin m) x y, s (i.val+1) x y - s i x y = a i x * b i y) :
    width s m ≤ p*q := by
  apply width_le_of_factors
  simp_rw [delta,he]
  exact (ha.restrict id Prod.fst).mul (hb.restrict id Prod.snd)

theorem separated [Fintype X] [Fintype Y] (a : Fin m → X → Bool) (b : Fin m → Y → ℝ)
    (he : ∀ (i : Fin m) x y, s (i.val+1) x y - s i x y = if a i x then b i y else 0)
    (h₀ : ∀ x y, s 0 x y = 0) (hh : VectorHeights s m k) :
    BobProtocol (s m) (budget
      ((Matrix.of fun i x => Switching.bit (a i x)).rank * (Matrix.of b).rank) 1 k) := by
  have hw := separated_width (s := s) (Factors.full fun i x => Switching.bit (a i x))
    (Factors.full b) (by intro i x y; rw [he]; cases a i x <;> simp [Switching.bit])
  have hs : VectorSteps s m 1 := by
    intro j hj
    let i : Fin m := ⟨j,hj⟩
    have hstep : (fun x y => s (j+1) x y - s j x y) =
        fun x y => if a i x then b i y else 0 := funext fun x => funext (he i x)
    rw [hstep]
    exact .alice (a i) (fun v _ y => if v then b i y else 0) 0
      (fun v => .leaf (fun y => if v then b i y else 0) 0)
  exact explicit hs ((narrow s m).mono hw) h₀ hh

end LogRank.SpanWalk
