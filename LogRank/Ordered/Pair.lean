module
public import LogRank.Ordered.Spread
public import Mathlib.Tactic.FinCases

/-! The two-position case with a linear cost in the logarithmic scale. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

lemma step_marker (hw : Rules w s m d) (hl : l ≤ i) (hr : i < r)
    (hc : Column (delta s i (i+1)) S T)
    (he : ∀ x ∈ S, ∀ y ∈ T, delta s i (i+1) x y ≠ 0) :
    Marker w s 2 l r i S T := by
  let a : ↥(Icc l r) := ⟨i,mem_Icc.mpr ⟨hl,hr.le⟩⟩
  let b : ↥(Icc l r) := ⟨i+1,mem_Icc.mpr ⟨by omega,hr⟩⟩
  let τ : Times l r 2 := ![a,b]
  refine ⟨a.property,τ,?_,?_⟩
  · obtain ⟨v,hv⟩ := hc
    refine ⟨fun y => ![0,v y],fun x hx y hy => ?_⟩
    funext j
    fin_cases j
    · exact sub_self _
    exact hv x hx y hy
  · intro x hx y hy
    apply (hw.pair _).mpr
    change s i x y - s i x y ≠ delta s i (i+1) x y
    rw [sub_self]
    exact (he x hx y hy).symm

omit [AddCommGroup E] in
lemma range_count (hd : size m c ≤ d) (hr : r ≤ m) :
    (Ico l r).card ≤ 2^d := by
  rw [Nat.card_Ico]
  have := time_bound hd
  omega

lemma nonzero_step (hl : l ≤ r) {x : X} {y : Y} (h : delta s l r x y ≠ 0) :
    ∃ i ∈ Ico l r, delta s i (i+1) x y ≠ 0 := by
  by_contra! hh
  have he (i : ℕ) (hi : l ≤ i) (h' : i ≤ r) : s i x y = s l x y := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      exact (sub_eq_zero.mp (hh i (mem_Ico.mpr ⟨hi,h'⟩))).trans (ih (by omega))
  exact h (sub_eq_zero.mpr (he r hl le_rfl))

theorem two [Fintype X] [Fintype Y] [Module ℝ E]
    (hw : Rules w s m d) (hs : VectorSteps s m c) (hd : size m c ≤ d) :
    Locate w s m 2 (4*d+8) := by
  intro l r hl hr S T
  by_contra hn
  let P := fun x y => delta s l r x y ≠ 0
  have hh : 2^(d+2)*mass S T P ≤ S.card*T.card := by
    refine spread (fun i x y => delta s i (i+1) x y ≠ 0)
      (fun _ _ _ _ => nonzero_step hl) (range_count hd hr) ?_
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have hu : BobOn (delta s i (i+1)) S T c := (hs i (h₂.trans_le hr)).on S T
    refine reject hn Subset.rfl Subset.rfl hu (fun z _ => z ≠ 0)
      (by unfold size at hd; omega) ?_
    exact fun A _ B _ hc he => Or.inl ⟨i,step_marker hw h₁ h₂ hc he⟩
  rw [pow_add,Nat.mul_comm (2^d) (2^2)] at hh
  obtain ⟨U,hu,V,hv,hlg,hq⟩ := clear (hs.detect_delta hd (hl.trans hr) hr) (by positivity) hh
  have hL : Large S T U V 2 := hlg
  exact hn ⟨U,hu,V,hv,hL.mono (by omega),
    Or.inr ⟨fun _ => 0,fun x hx y hy => not_ne_iff.mp (hq x hx y hy)⟩⟩

end LogRank.Ordered
