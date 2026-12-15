module
public import LogRank.DyadicSquare.Splits

/-!
# Arbitrary changes and omissions of signed products

The cost of deleting a set of pairs is its mass under two independent
samples from the tilted law, times the same squared operator norm.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N : ℕ} {B : ℝ} {u : G → ℝ}

def pairMass (μ : Law G) (R : G → G → Prop) : ℝ :=
  μ.E fun b => μ.E fun a => if R a b then 1 else 0

lemma amplitude_support (hu : ∀ a, u a ^ 2 = tilt p w N a) (a : G) :
    u a ≠ 0 ↔ 0 < p a := by
  rw [← tilt_pos_iff (w := w) (N := N), ← hu, sq_pos_iff]

lemma amplitude_array (hu : ∀ a, u a ^ 2 = tilt p w N a) (C : G → G → ℝ) :
    (∑ a, ∑ b, (u a * u b * C a b)^2) =
      (tilt p w N).E (fun b => (tilt p w N).E fun a => C a b ^ 2) := by
  rw [sum_comm]
  simp only [E, mul_sum, mul_pow, hu]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  ring

theorem SplitBound.scaled (hf : SplitBound p w N B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) (C : G → G → ℝ) :
    (∑ h, (∑ a, k w N a (h-a) * u a * u (h-a) * C a (h-a))^2) ≤
      B * (tilt p w N).E (fun b => (tilt p w N).E fun a => C a b ^ 2) := by
  have hs (a b : G) (h : u a * u b * C a b ≠ 0) : 0 < p a ∧ 0 < p b := by
    rw [← amplitude_support hu, ← amplitude_support hu]
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1)
  have hx := hf.weighted (fun a b => u a * u b * C a b) hs
  rw [amplitude_array hu] at hx
  simpa only [mul_assoc] using hx

theorem SplitBound.removed (hf : SplitBound p w N B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) (R : G → G → Prop) :
    (∑ h, (∑ a ∈ univ.filter (fun a => R a (h-a)), k w N a (h-a) * u a * u (h-a))^2) ≤
      B * pairMass (tilt p w N) R := by
  simpa only [pairMass, sum_filter, mul_ite, mul_zero, mul_one, ite_pow, one_pow,
    zero_pow (by decide : (2:ℕ) ≠ 0)] using hf.scaled hu (fun a b => if R a b then 1 else 0)

theorem SplitBound.omission (hf : SplitBound p w N B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) (R : G → G → Prop) {v : G → ℝ}
    (hv : ∀ h, (∑ a, k w N a (h-a) * u a * u (h-a)) = v h) :
    (∑ h, ((∑ a ∈ univ.filter (fun a => ¬R a (h-a)), k w N a (h-a) * u a * u (h-a)) -
      v h)^2) ≤ B * pairMass (tilt p w N) R := by
  refine le_trans (le_of_eq (sum_congr rfl fun h _ => ?_)) (hf.removed hu R)
  rw [← hv, ← sum_filter_add_sum_filter_not (s := univ) (p := fun a => R a (h-a))]
  ring

end LogRank.Dyadic
