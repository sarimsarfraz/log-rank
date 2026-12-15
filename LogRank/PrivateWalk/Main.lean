module
public import LogRank.PrivateWalk.Scale

/-! Communication with private step indices and private endpoints. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}

variable [AddCommGroup E] [Module ℝ E] {s : ℕ → X → Y → E} {w : Test E}


variable [Fintype X] [Fintype Y]

omit [Fintype X] [Module ℝ E] in
theorem Lower.read (h : Lower w s m (k+1) D)
    (u v : Y → Fin (m+1)) (hle : ∀ y ∈ T, u y ≤ v y)
    (hq : ∀ y ∈ T, Quiet w s (k+1) (u y) (v y) S {y}) :
    BobOn (fun x y => delta s (u y) (v y) x y) S T D := by
  obtain ⟨f,hf,he⟩ := h S
  refine ⟨_,hf.precomp id (fun y => (y,u y,v y)),fun x hx y hy => ?_⟩
  exact he x hx (y,u y,v y) (mem_filter.mpr ⟨mem_univ _,hle y hy,hq y hy⟩)

theorem endpoint (hw : Rules w s m b) (hp : PolynomialTest w)
    (hs : PrivateSteps s m c)
    (hk : 1 ≤ k) (hkb : k ≤ b) (h₀ : ∀ x y, s 0 x y = 0)
    (hq : Quiet w s (k+1) 0 m univ univ) : BobProtocol (s m) (budget c k) := by
  have hh := ((solve hw hp hs hk hkb).read (T := univ)
    (fun _ => 0) (fun _ => ⟨m,Nat.lt_succ_self _⟩) (fun _ _ => Nat.zero_le _)
    (fun _ _ => hq.restrict Subset.rfl (subset_univ _))).univ
  have he : delta s 0 m = s m := by funext x y; simp [delta,h₀]
  rw [← he]
  exact hh

theorem displacement (hs : PrivateSteps s m c) (u v : Y → Fin (m+1))
    (hle : ∀ y ∈ T, u y ≤ v y)
    (hh : ∀ x ∈ S, ∀ y ∈ T, (heights s (u y) (v y) x y).card ≤ k) :
    BobOn (fun x y => delta s (u y) (v y) x y) S T (budget c k) := by
  have hl := solve (distinct_rules hs.public_steps (le_max_left (size m c) (max 1 k)))
    (distinct_polynomial E) hs (le_max_left 1 k) (le_max_right _ _)
  rw [budget_max] at hl
  apply hl.read u v hle
  intro y hy
  apply quiet_iff.mpr
  intro x hx z hz
  obtain rfl := mem_singleton.mp hz
  exact (hh x hx z hy).trans (le_max_right _ _)

theorem explicit (hs : PrivateSteps s m c)
    (h₀ : ∀ x y, s 0 x y = 0) (hh : VectorHeights s m k) :
    BobProtocol (s m) (budget c k) := by
  have h := (displacement hs (fun _ => 0) (fun _ => ⟨m,Nat.lt_succ_self _⟩)
    (S := univ) (T := univ) (k := k) (fun _ _ => Nat.zero_le _)
    (fun x _ y _ => hh x y)).univ
  have he : delta s 0 m = s m := by funext x y; simp [delta,h₀]
  rw [← he]
  exact h

theorem private_sums : PrivateSums := by
  intro X Y E _ _ _ _ m c k s h₀ hs hh
  exact explicit hs h₀ hh

end LogRank.PrivateWalk
