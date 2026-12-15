module
public import LogRank.MixedAnd.PrivateDegree.Actual
public import LogRank.MixedAnd.PrivateDegree.Covers
public import LogRank.MixedAnd.PrivateDegree.Degree
public import LogRank.MixedAnd.PrivateDegree.Representatives

/-!
# Deterministic evaluation of privately selected low-degree functions

For any actual argument supplied by coordinate protocols, the cost can
depend either on the number of coordinates or on the joint dimension
of the fixed-argument slices. Both bounds allow arbitrary alphabets.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset
open scoped Classical

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
  {T : I → Type} {F : (∀ i, T i) → X → Y → Bool} {a : X → Y → ∀ i, T i}
  {b c C d D : ℕ}

lemma span_reduction [∀ i, Fintype (T i)] (hD : jointWidth F ≤ D) (b : ℕ) :
    Reduced F b (spanBits D b) := by
  intro z R
  obtain ⟨K,hK,hc,h⟩ := reduced_span F b z R
  exact ⟨K,hK,hc.trans (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.clog_mono_right _ (Nat.succ_le_succ hD)) _)),h⟩

/-- The joint width bound applies to infinite original alphabets too. -/
theorem private_sensitive_width (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hF : ∀ t, Protocol (F t) C) (hb : ∀ x y, BS (fun t => F t x y) b)
    (hD : jointWidth F ≤ D) :
    Protocol (fun x y => F (a x y) x y) (cost b C c (spanBits D b)) := by
  refine via_values ha hF hb fun S _ => span_reduction (le_trans ?_ hD) b
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨z,rfl⟩
  exact ⟨fun i => (z i).val,rfl⟩

/-- Dependence on the number of coordinates through its logarithm,
with no dependence on the ambient alphabet sizes. -/
theorem private_degree (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hF : ∀ t, Protocol (F t) C) (hd : ∀ x y, Degree (fun t => F t x y) d) :
    Protocol (fun x y => F (a x y) x y)
      (cost (d^2) C c (queryBits (Fintype.card I) c (d^2))) :=
  private_sensitive_actual ha hF (fun x y => (hd x y).sensitivity)

/-- When the signed public slices span dimension D, both the size of
the alphabet and the number of coordinates disappear from the bound. -/
theorem private_degree_width (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hF : ∀ t, Protocol (F t) C) (hd : ∀ x y, Degree (fun t => F t x y) d)
    (hD : jointWidth F ≤ D) :
    Protocol (fun x y => F (a x y) x y) (cost (d^2) C c (spanBits D (d^2))) :=
  private_sensitive_width ha hF (fun x y => (hd x y).sensitivity) hD

end LogRank.PrivateDegree
