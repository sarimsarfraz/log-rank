module
public import LogRank.DyadicPrice.Rate

/-! Simultaneous spectral estimates for one affine restriction and one choice of noise. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- All bounds are conclusions. The same strictly positive law w determines the prices,
the tilted law, the weights on pairs, and the retained lists. -/
structure Estimates (p w : Law G) (N r : ℕ) (L : ℝ) : Prop where
  positive : ∀ a, 0 < w a
  logZ : 0 ≤ log (Z p w N) ∧ log (Z p w N) ≤ 20 * log (2*(r:ℝ))
  thin : ∀ U : AddSubgroup G, size U ≤ L^100100 * log 2 → Thin (tilt p w N) U (1/L^10)
  error : ∀ b, (tilt p w N).E (fun a => (k w N a b - 1)^2) ≤ 1/L^10 * topTime N * D w b
  single : ∀ a, 0 < p a → D w a ≤ 48*log (2*(r:ℝ))
  double : ∀ a b, 0 < p a → 0 < p b → D w (a+b) ≤ 168*log (2*(r:ℝ))
  all : ∀ h, ∑ a, k w N a (h-a)^2 ≤ exp (1 + 2*D w h/N)
  supported : ∀ a b, 0 < p a → 0 < p b → ∑ x, k w N x (a+b-x)^2 ≤ budget r L
  diagonal : ∑ a ∈ univ.erase 0, exp (-price w N a)^2 ≤ 20/L^4
  atom : ∀ a, a ≠ 0 → tilt p w N a ≤ 192/L^8
  bias : (1-p 0) / Z p w N ≤ 64/L^6

structure SignedEstimates (f : G → Bool) (w : Law (freq f)) (N r : ℕ) (L : ℝ) : Prop
    extends Estimates (spectrum f) w N r L where
  sign : ∀ a, signed f w N a = Real.sign (walsh f a) * √(tilt (spectrum f) w N a)
  square : ∀ h, (∑ a, k w N a (h-a) * signed f w N a * signed f w N (h-a)) =
      if h = 0 then 1 / Z (spectrum f) w N else 0
  count : ∀ h, ((shortList (spectrum f) w N h).card:ℝ) ≤ 4 * budget r L
  omitted : pairMass (tilt (spectrum f) w N) (fun a b => 1/2 < |k w N a b - 1|) ≤ 192 / L^8
  residual : (∑ h, ((∑ a ∈ shortList (spectrum f) w N h,
      signed f w N a * signed f w N (h-a)) -
      (if h = 0 then 1 / Z (spectrum f) w N else 0))^2) ≤ 192 * budget r L / L^8

end LogRank.Dyadic
