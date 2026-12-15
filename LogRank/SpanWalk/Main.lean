module
public import LogRank.SpanWalk.Scale

/-! Endpoint communication without a length parameter. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}

variable [AddCommGroup E] [Module ℝ E] {s : ℕ → X → Y → E}


variable [Fintype X] [Fintype Y] {K : ℕ} {w : Test E}

theorem induction_step (hw : Rules w s m b) (hp : PolynomialTest w)
    (hn : Narrow s m q) (hs : VectorSteps s m c) (hd : size q c ≤ d)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hkd : k ≤ d) (hkb : k ≤ b) :
    Lower w s m (k+1) (charge K d k) := by
  have hd' := (size_pos q c).trans hd
  have hc : c ≤ d := by unfold size at hd; omega
  induction k, hk using Nat.le_induction with
  | base => exact single hw _
  | succ k hk ih =>
    by_cases he : k = 1
    · subst k
      exact (convert_anchors (two hw.pair hn hs hd) hw.align (by omega)
        hkb hn hs hd).mono (initial hc hd' (by omega))
    have h₁ : 3 ≤ k+1 := by omega
    have h₂ := higher hp hn hs hd h₁ hkd (hw.shift _) (ih (by omega) (by omega) (by omega))
    exact (convert_anchors h₂ hw.align (by omega) hkb hn hs hd).mono
      (raise h₁ hkK hd' hc)

theorem solve (hw : Rules w s m b) (hp : PolynomialTest w)
    (hn : Narrow s m q) (hs : VectorSteps s m c)
    (hk : 1 ≤ k) (hkb : k ≤ b) : Lower w s m (k+1) (budget q c k) := by
  simpa only [charge,budget,size,show max 2 k - 2 = k-2 by omega] using
    induction_step (K := max 2 k) (d := max (max 2 k) (size q c)) hw hp hn hs (le_max_right _ _)
      hk (le_max_right _ _) (by omega) hkb

theorem endpoint (hw : Rules w s m b) (hp : PolynomialTest w)
    (hn : Narrow s m q) (hs : VectorSteps s m c)
    (hk : 1 ≤ k) (hkb : k ≤ b) (h₀ : ∀ x y, s 0 x y = 0)
    (hq : Quiet w s (k+1) 0 m univ univ) : BobProtocol (s m) (budget q c k) := by
  have hh := (solve hw hp hn hs hk hkb 0 m (Nat.zero_le _) le_rfl univ univ hq).univ
  have he : delta s 0 m = s m := by funext x y; simp [delta,h₀]
  rwa [he] at hh

lemma budget_max (q c k : ℕ) : budget q c (max 1 k) = budget q c k := by
  unfold budget
  rw [show max 2 (max 1 k) = max 2 k by omega]

theorem displacement (hs : VectorSteps s m c) (hn : Narrow s m q) (hl : l ≤ r) (hr : r ≤ m)
    (hh : ∀ x ∈ S, ∀ y ∈ T, (heights s l r x y).card ≤ k) :
    BobOn (delta s l r) S T (budget q c k) := by
  have hq : Quiet (distinct E) s (max 1 k+1) l r S T :=
    quiet_iff.mpr (fun x hx y hy => (hh x hx y hy).trans (le_max_right _ _))
  have hh' := solve (distinct_rules hs (le_max_left (size m c) (max 1 k)))
    (distinct_polynomial E) hn hs (le_max_left 1 k) (le_max_right _ _) l r hl hr S T hq
  rwa [budget_max] at hh'

theorem explicit (hs : VectorSteps s m c) (hn : Narrow s m q)
    (h₀ : ∀ x y, s 0 x y = 0) (hh : VectorHeights s m k) :
    BobProtocol (s m) (budget q c k) := by
  have h := (displacement hs hn (Nat.zero_le _) le_rfl (S := univ) (T := univ)
    (k := k) (fun x _ y _ => hh x y)).univ
  have he : delta s 0 m = s m := by funext x y; simp [delta,h₀]
  rwa [he] at h

theorem projected_sums : ProjectedSums := by
  intro X Y E _ _ _ _ m c k q s h₀ hs hh hn
  exact explicit hs hn h₀ hh

theorem dimension_sums : DimensionSums := by
  intro X Y E _ _ _ _ m c k s h₀ hs hh
  exact explicit hs (narrow s m) h₀ hh

end LogRank.SpanWalk
