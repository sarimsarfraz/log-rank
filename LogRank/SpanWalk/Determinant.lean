module
public import LogRank.SpanWalk.Basis
public import LogRank.SpanWalk.Tests

/-! Determinant bounds for both matrix arrangements. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}

variable [AddCommGroup E] [Module ℝ E] {s : ℕ → X → Y → E}


theorem det_factors (p : Fin k → Fin t → Probe E) (v : X → Y → Fin k → E)
    (h : ∀ i (L : E →ₗ[ℝ] ℝ), Factors (fun x y => L (v x y i)) (2^d)) :
    Factors (fun x y => (evaluated p (v x y)).det) (detCost k t d) := by
  have ha (i : Fin k) (q : Probe E) :
      Factors (fun x y => observe q (v x y i)) (2^(d+1)) := by
    refine ((h i q.1).add (Factors.const q.2)).relax ?_
    rw [pow_succ]
    have : 0 < 2^d := by positivity
    omega
  let F (i j : Fin k) (x : X) (y : Y) := evaluated p (v x y) i j
  have hf (i j) : Factors (F i j) ((2^(d+1))^t) := by
    simpa only [card_univ,Fintype.card_fin] using!
      (Factors.product univ (fun a x y => observe (p i a) (v x y j))
        (fun a _ => ha j (p i a)))
  let g (σ : Equiv.Perm (Fin k)) (x : X) (y : Y) :=
    ((Equiv.Perm.sign σ : ℤ):ℝ) * ∏ i, F (σ i) i x y
  have hg (σ : Equiv.Perm (Fin k)) : Factors (g σ) (((2^(d+1))^t)^k) := by
    simpa only [card_univ,Fintype.card_fin] using
      (Factors.product univ (fun i => F (σ i) i) (fun i _ => hf _ _)).scale
        ((Equiv.Perm.sign σ : ℤ):ℝ)
  simp_rw [Matrix.det_apply']
  simpa only [detCost,card_univ,Fintype.card_perm,Fintype.card_fin] using
    Factors.total univ g (fun σ _ => hg σ)

def passes (w : Test E) (s : ℕ → X → Y → E) (τ : Times l r k) (x : X) (y : Y) :=
  w k (fun i => s (τ i) x y)

variable [Fintype X] [Fintype Y] {w : Test E}

theorem ranks (hw : PolynomialTest w) (hn : Narrow s m q) (hs : VectorSteps s m c)
    (hd : size q c ≤ d) (hk : 3 ≤ k) (hkd : k ≤ d) (hl : l ≤ r) (hr : r ≤ m)
    (hShift : ∀ z a, w k (fun i => z i - a) ↔ w k z) :
    TestRanks (passes (k := k) (l := l) (r := r) w s) (3*k^2*d) := by
  obtain ⟨t,ht,hp⟩ := hw k hk
  let I := Times l r k
  let W := univ.image (fun a : I × X × Y => record s l a.1 a.2.1 a.2.2)
  obtain ⟨p,h⟩ := common W t
  let g (τ : I) (x : X) (y : Y) := (evaluated p (record s l τ x y)).det
  have hc := det_bound (by omega : 1 ≤ k) hkd ht
  have hτ (τ : I) (i : Fin k) := (mem_Icc.mp (τ i).property).2.trans hr
  refine ⟨g,?_,?_,?_⟩
  · refine (det_factors p (fun (τ : I) (z : X × Y) => record s l τ z.1 z.2) ?_).relax hc
    intro j L
    have hq : q ≤ 2^d := by have := time_bound hd; omega
    exact (hn.family L (fun _ => l) (fun τ : I => (τ j).val)
      (fun _ => hl.trans hr) (fun τ => hτ τ j)).relax hq
  · intro τ
    exact (det_factors p (record s l τ)
      (fun j L => hn.scalar hs hd L (hl.trans hr) (hτ τ j))).relax hc
  intro τ x y
  unfold passes
  rw [← hShift _ (s l x y)]
  change w k (record s l τ x y) ↔ _
  rw [hp]
  exact ⟨h _ (mem_image.mpr ⟨(τ,x,y),mem_univ _,rfl⟩),fun h' => ⟨p,h'⟩⟩

def active (s : ℕ → X → Y → E) (i : ↥(Ico l r)) (x : X) (y : Y) : Prop :=
  delta s i (i.val+1) x y ≠ 0

theorem step_ranks (hn : Narrow s m q) (hs : VectorSteps s m c)
    (hd : size q c ≤ d) (hr : r ≤ m) :
    TestRanks (active (l := l) (r := r) s) d := by
  let g (i : ↥(Ico l r)) := delta s i (i.val+1)
  have hi (i : ↥(Ico l r)) : i.val < m := (mem_Ico.mp i.property).2.trans_le hr
  obtain ⟨L,hL⟩ := nonzero_on ℝ
    (univ.image fun z : ↥(Ico l r) × X × Y => g z.1 z.2.1 z.2.2)
  refine ⟨fun i x y => L (g i x y),?_,?_,?_⟩
  · have hq : q ≤ 2^d := by have := time_bound hd; omega
    exact (hn.family L (fun i : ↥(Ico l r) => i.val) (fun i => i.val+1)
      (fun i => (hi i).le) hi).relax hq
  · exact fun i => hn.scalar hs hd L (hi i).le (hi i)
  intro i x y
  change g i x y ≠ 0 ↔ _
  exact ⟨hL _ (mem_image.mpr ⟨(i,x,y),mem_univ _,rfl⟩),
    fun h he => h ((congrArg L he).trans (map_zero L))⟩

end LogRank.SpanWalk
