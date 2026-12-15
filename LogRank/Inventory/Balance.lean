module

public import LogRank.Inventory.Balance.Bound
public import LogRank.Inventory.Edges

/-!
# Dimension-free coefficient inequality for squarefree polynomials

Repeated variables in the square are allowed. The sum of two exponent
vectors has entries in {0,1,2}, faithfully encoded modulo four. The
proof uses a finite monotone balancing procedure on submultisets and
the exact finite fourth moment. All coefficients may be complex.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank

namespace Inventory

variable {V : Type} [DecidableEq V]

lemma code_eq_iff {i j : EdgePair V} :
    code i = code j ↔ i.1.val + i.2.val = j.1.val + j.2.val := by
  have h (e : EdgePair V) (v : V) : code e v =
      ((Multiset.count v (e.1.val + e.2.val) : ℕ) : ZMod 4) := by
    simp [code, incidence, Multiset.count_add, Multiset.count_eq_of_nodup e.1.nodup,
      Multiset.count_eq_of_nodup e.2.nodup, apply_ite Nat.cast]
  have hv (e : EdgePair V) (v : V) :
      (code e v).val = Multiset.count v (e.1.val + e.2.val) := by
    rw [h]
    apply ZMod.val_natCast_of_lt
    rw [Multiset.count_add]
    have h₁ := Multiset.nodup_iff_count_le_one.mp e.1.nodup v
    have h₂ := Multiset.nodup_iff_count_le_one.mp e.2.nodup v
    omega
  constructor
  · intro he
    exact Multiset.ext.mpr fun v => by rw [← hv i, ← hv j, he]
  intro he
  exact funext fun v => by rw [h, h, he]

end Inventory

/-- For a polynomial of degree at most d with squarefree monomials, the
square of its coefficient ℓ¹ norm is bounded by 2^(40 d²) times the
coefficient ℓ¹ norm of its square, uniformly in the number of variables. -/
theorem squarefree_coefficient_bound (d : ℕ) (hd : 1 ≤ d)
    (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Finset V)) (a : Finset V → ℂ)
    (hs : ∀ E ∈ S, E.card ≤ d) :
    (∑ E ∈ S, ‖a E‖) ^ 2 ≤ (2 : ℝ) ^ (40 * d ^ 2) *
      ∑ z : V → ZMod 4, ‖∑ e ∈ S ×ˢ S with Inventory.code e = z, a e.1 * a e.2‖ :=
  Balance.coefficient_bound d hd S Finset.val Inventory.incidence a
    Finset.val_injective Inventory.injective_incidence hs
    (fun _ _ _ _ => Inventory.code_eq_iff.mp)

end LogRank
