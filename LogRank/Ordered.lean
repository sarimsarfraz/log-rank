module
public import LogRank.Ordered.Heights

/-! The ordered-sums theorem, including arbitrary initial heights and subdomains. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

variable [Fintype X] [Fintype Y] [Module ℝ E]

/-- The restriction of height count is needed just on this submatrix and
just for times between the endpoints. -/
theorem displacement (hs : VectorSteps s m c) (hl : l ≤ r) (hr : r ≤ m)
    (hh : ∀ x ∈ S, ∀ y ∈ T, (heights s l r x y).card ≤ k) :
    BobOn (delta s l r) S T (bill (size m c) k) := by
  have hq : Quiet (distinct E) s (max 1 k+1) l r S T :=
    quiet_iff.mpr (fun x hx y hy => (hh x hx y hy).trans (le_max_right _ _))
  have h := solution (distinct_rules hs le_rfl) hs le_rfl
    (le_max_left 1 k) l r hl hr S T hq
  unfold bill at h
  rwa [show max 1 k-1 = k-1 by omega] at h

theorem path (hs : VectorSteps s m c) (hh : VectorHeights s m k) :
    BobProtocol (delta s 0 m) (bill (size m c) k) :=
  (displacement hs (Nat.zero_le _) le_rfl (S := univ) (T := univ)
    (fun x _ y _ => hh x y)).univ

theorem explicit (hs : VectorSteps s m c) (h₀ : ∀ x y, s 0 x y = 0)
    (hh : VectorHeights s m k) :
    BobProtocol (s m) ((8192*(Nat.clog 2 (2+m)+c)^3)^(k-1)) := by
  have h := path hs hh
  have he : delta s 0 m = s m := by funext x y; simp [delta,h₀]
  rwa [he] at h

theorem boolean {f : X → Y → Bool} (hs : VectorSteps s m c) (hh : VectorHeights s m k)
    (read : E → Y → Bool) (he : ∀ x y, read (s m x y - s 0 x y) y = f x y) :
    Protocol f ((8192*(Nat.clog 2 (2+m)+c)^3)^(k-1) + 1) := by
  have h := ((path hs hh).map read).announce
  have he' : (fun x y => read (delta s 0 m x y) y) = f := funext fun x => funext (he x)
  rwa [he'] at h

theorem ordered_sums : OrderedSums := by
  refine ⟨8192,?_⟩
  intro X Y _ _ m c k s h₀ hs hk
  exact explicit (s := s) (c := c) hs h₀ (fun x y => hk x (mem_univ x) y (mem_univ y))

theorem ordered_vector_sums : VectorSums := by
  refine ⟨8192,?_⟩
  intro X Y E _ _ _ _ m c k s h₀ hs hk
  exact explicit hs h₀ hk

end LogRank.Ordered
