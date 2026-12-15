module
public import LogRank.PrivateWalk.Request
public import LogRank.SpanWalk.Cost

/-! One fixed space for pairs of algebraic witnesses. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


open SpanWalk

private theorem pair_span {g : I → X → ℝ} (h : Factors g n) :
    ∃ V : Submodule ℝ (X → ℝ), Module.finrank ℝ V ≤ n*n+1 ∧
      (fun _ => (1:ℝ)) ∈ V ∧ ∀ i j, (fun x => g i x * g j x) ∈ V := by
  have h' : Factors (fun z : I × I => fun x => g z.1 x * g z.2 x) (n*n) :=
    (h.restrict Prod.fst id).mul (h.restrict Prod.snd id)
  obtain ⟨J,fJ,hc,A,B,he⟩ := h'
  let b : Option J → X → ℝ := fun o => o.elim (fun _ => 1) B
  let V := Submodule.span ℝ (Set.range b)
  refine ⟨V,(span_card b).trans ?_,Submodule.subset_span (Set.mem_range_self (f := b) none),?_⟩
  · rw [Fintype.card_option]
    omega
  intro i j
  have hb (a : J) : B a ∈ V := Submodule.subset_span (Set.mem_range_self (f := b) (some a))
  have hw : (fun x => g i x * g j x) = ∑ a, A a (i,j) • B a := by
    funext x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he (i,j) x
  rw [hw]
  exact V.sum_mem fun a _ => V.smul_mem _ (hb a)

variable [AddCommGroup E] [Module ℝ E] {s : ℕ → X → Y → E} {w : Test E}

private theorem test (hp : PolynomialTest w) (h₂ : ∀ z, w 2 z ↔ z 0 ≠ z 1)
    (hk : 2 ≤ k) : ∃ t : ℕ, t ≤ k ∧ ∀ z : Fin k → E,
      w k z ↔ ∃ p : Fin k → Fin t → Probe E, (evaluated p z).det ≠ 0 := by
  by_cases he : k = 2
  · subst k
    refine ⟨2-1,by decide,fun z => ?_⟩
    rw [h₂,← distinct_pair]
    exact distinct_probe z le_rfl
  exact hp k (by omega)

def CoversPairs (w : Test E) (s : ℕ → X → Y → E) (m k : ℕ)
    (V : Submodule ℝ (X → ℝ)) : Prop :=
  (fun _ => (1:ℝ)) ∈ V ∧
    ∀ l r, r ≤ m → ∀ (y : Y) (τ σ : Times l r k), ∃ v ∈ V,
      ∀ x, v x ≠ 0 ↔ passes w s τ x y ∧ passes w s σ x y

def spaceCost (k d : ℕ) := 6*k^2*d+1

variable [Fintype X] [Fintype Y]

theorem witness_space (hp : PolynomialTest w) (h₂ : ∀ z, w 2 z ↔ z 0 ≠ z 1)
    (hshift : ∀ z a, w k (fun i => z i - a) ↔ w k z)
    (hs : PrivateSteps s m c) (hk : 2 ≤ k) (hkd : k ≤ d) (hc : c ≤ d) :
    ∃ V : Submodule ℝ (X → ℝ), Module.finrank ℝ V ≤ 2^(spaceCost k d) ∧ CoversPairs w s m k V := by
  obtain ⟨t,ht,he⟩ := test hp h₂ hk
  let J := Y × (Fin k → Fin (m+1))
  let v (j : J) (x : X) (i : Fin k) := delta s 0 (j.2 i) x j.1
  let W := univ.image fun z : J × X => v z.1 z.2
  obtain ⟨p,hp⟩ := common W t
  let g (j : J) (x : X) := (evaluated p (v j x)).det
  have hg : Factors g (2^(3*k^2*d)) := by
    refine (det_factors p v ?_).relax (det_bound (by omega) hkd ht)
    intro i L
    exact (hs.reversed L (fun j : J => (j.1,0,j.2 i))).relax
      (Nat.pow_le_pow_right (by decide) hc)
  obtain ⟨V,hV,h1,hm⟩ := pair_span hg
  refine ⟨V,hV.trans ?_,h1,?_⟩
  · rw [← pow_add,show 3*k^2*d + 3*k^2*d = 6*k^2*d by ring,spaceCost,pow_succ 2 (6*k^2*d)]
    have : 0 < 2^(6*k^2*d) := by positivity
    omega
  intro l r hr y τ σ
  let j (u : Times l r k) : J := (y,fun i =>
    ⟨(u i).val,Nat.lt_succ_of_le ((mem_Icc.mp (u i).property).2.trans hr)⟩)
  have hu (u : Times l r k) (x : X) : passes w s u x y ↔ g (j u) x ≠ 0 := by
    unfold passes
    rw [← hshift _ (s 0 x y)]
    change w k (v (j u) x) ↔ _
    rw [he]
    exact ⟨hp _ (mem_image.mpr ⟨(j u,x),mem_univ _,rfl⟩),fun h => ⟨p,h⟩⟩
  refine ⟨_,hm (j τ) (j σ),?_⟩
  intro x
  simp only [hu,ne_eq,mul_eq_zero,not_or]

end LogRank.PrivateWalk
