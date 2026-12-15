module
public import LogRank.Switching.Square

/-!
# General private step cost

The natural scale for a path of length m with c-bit steps is
ceil(log₂(2+m)) + c. This form of the equivalence allows even the
per-step cost to vary with the instance.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

def CheapCylinders : Prop :=
  ∃ C k : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (m c : ℕ) (s : ℕ → X → Y → Axis → ℝ), (∀ x y, s 0 x y = 0) →
    Ordered.VectorSteps s m c → (∀ i ≤ m, ∀ x y, Cylinders (s i x y)) →
    (∀ x y, s m x y .p = bit (f x y)) →
    Protocol f (C * (Nat.clog 2 (2+m) + c)^k)

/-- This implication needs no geometric assumption on the path. -/
theorem projected (h : Conjecture) :
    ∃ C k : ℕ, ∀ {X Y I : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool)
      (m c : ℕ) (s : ℕ → X → Y → I → ℝ) (i : I), (∀ x y, s 0 x y = 0) →
      Ordered.VectorSteps s m c → (∀ x y, s m x y i = bit (f x y)) →
      Protocol f (C * (Nat.clog 2 (2+m) + c)^k) := by
  obtain ⟨C,k,hC⟩ := h
  refine ⟨C,k,?_⟩
  intro X Y I _ _ f m c s i h0 hs he
  have hr := endpoint_rank h0 hs i he
  have hx : 2 + rank f ≤ 2^(Nat.clog 2 (2+m) + c) := by
    apply le_trans _ (Ordered.size_bound (le_refl (Ordered.size m c)))
    rw [Nat.add_mul,Nat.mul_comm m]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) hr
  exact (hC f).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.clog_le_of_le_pow hx) _))

theorem cheap_iff : Conjecture ↔ CheapCylinders := by
  constructor
  · intro h
    obtain ⟨C,k,hC⟩ := projected h
    exact ⟨C,k,fun f m c s h0 hs _ he => hC f m c s Axis.p h0 hs he⟩
  rintro ⟨C,k,hC⟩
  apply cylinders_iff.mpr
  refine ⟨C*2^k,k,?_⟩
  intro X Y _ _ f m h
  obtain ⟨s,h0,hs,hv,he⟩ := h
  rw [Nat.mul_assoc,← mul_pow]
  have hx : 1 ≤ Nat.clog 2 (2+m) := by
    simpa only [Ordered.size,Nat.add_zero] using Ordered.size_pos m 0
  exact (hC f m 1 s h0 hs hv he).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end LogRank.Switching
