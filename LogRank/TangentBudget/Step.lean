module

public import LogRank.TangentBudget.Margins

/-!
# Control of the first and second variations by the scalar recurrence
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

private lemma three_sq (x y z : ℝ) :
    2*(x+y+z)^2 ≤ 6*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

/-- Bound the three linear error terms and the quadratic term with one
coefficient. The last power absorbs all factors in the product map. -/
private lemma combine {s H d G N b r e y z : ℝ}
    (hs : 0 ≤ s) (hH : 1 ≤ H) (hN : 1 ≤ N) (hd : N ≤ d) (hG : 1 ≤ G)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (he : 0 ≤ e) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hy' : y ≤ G*√b + d * (G*r*H^2 + 2*H*(N*e))) (hz' : z ≤ G*H) :
    2*s*y^2 + 2*s^2*(d*z^2)^2 ≤
      s*(100*d*G)^20*b + s*(100*d*G)^20*H^4*(r^2+e^2+s) := by
  let t := 100*d*G
  have h1 := hN.trans hd
  have ht : 6 ≤ t := by
    exact (show (6:ℝ) ≤ 100*d by linarith only [h1]).trans
      (le_mul_of_one_le_right (by positivity) hG)
  have ht' : 1 ≤ t := by linarith
  have hG' : G ≤ t := le_mul_of_one_le_left (by positivity) (by linarith only [h1])
  have hD : d*G ≤ t := mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
  have hN' : N ≤ t := hd.trans ((le_mul_of_one_le_right (by positivity) hG).trans hD)
  have h2 : 2*d ≤ t := (show 2*d ≤ 100*d by linarith only [h1]).trans
    (le_mul_of_one_le_right (by positivity) hG)
  have ht2 : t ≤ t^2 := le_self_pow₀ ht' (by decide)
  have hnd : 2*d*N ≤ t^2 := by rw [sq]; gcongr
  have hgd : d*G^2 ≤ t^2 := by rw [sq,← mul_assoc,sq]; gcongr
  have h6 : 6*t^4 ≤ t^20 := by
    calc
      _ ≤ t*t^4 := by gcongr
      _ = t^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht' (by decide)
  have hy1 : y ≤ t^2*(√b + H^2*r + H^2*e) := by
    calc
      _ ≤ G*√b + d*G*(H^2*r) + 2*d*N*(H*e) := hy'.trans_eq (by ring)
      _ ≤ t^2*√b + t^2*(H^2*r) + t^2*(H^2*e) := by
        have := hG'.trans ht2
        have := hD.trans ht2
        have := le_self_pow₀ hH (by decide : 2 ≠ 0)
        gcongr
      _ = _ := by ring
  have hy2 : 2*y^2 ≤ t^20*(b+H^4*r^2+H^4*e^2) := by
    calc
      _ ≤ 2*(t^2*(√b + H^2*r + H^2*e))^2 := by gcongr
      _ = t^4 * (2*(√b + H^2*r + H^2*e)^2) := by ring
      _ ≤ t^4 * (6*((√b)^2+(H^2*r)^2+(H^2*e)^2)) :=
        mul_le_mul_of_nonneg_left (three_sq _ _ _) (by positivity)
      _ = 6*t^4*(b+H^4*r^2+H^4*e^2) := by rw [sq_sqrt hb]; ring
      _ ≤ _ := by gcongr
  have hz1 : d*z^2 ≤ t^2*H^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' 2) (by positivity)) ?_
    rw [mul_pow,← mul_assoc]
    gcongr
  have hz2 : 2*(d*z^2)^2 ≤ t^20*H^4 := by
    calc
      _ ≤ 2*(t^2*H^2)^2 := by gcongr
      _ = 2*t^4*H^4 := by ring
      _ ≤ 6*t^4*H^4 := by gcongr; norm_num
      _ ≤ _ := by gcongr
  change _ ≤ s*t^20*b + s*t^20*H^4*(r^2+e^2+s)
  linarith only [mul_le_mul_of_nonneg_left hy2 hs,mul_le_mul_of_nonneg_left hz2 (sq_nonneg s)]


namespace Checks

variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J m : ℕ}
  (q : Checks p K C₀ C D L₀ L B H J)
include q

lemma degree_error (hm : p.possible B m) :
    ((m:ℝ)^(-0.225:ℝ))^2 ≤ (p.m₀:ℝ)^(-0.4:ℝ) := by
  have h1 : 1 ≤ (p.m₀:ℝ) := by exact_mod_cast q.m₀_pos
  have h2 : (p.m₀:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hm.1
  rw [← rpow_mul_natCast (by positivity : 0 ≤ (m:ℝ))]
  exact (rpow_le_rpow_of_exponent_le (h1.trans h2) (by norm_num : (-0.225:ℝ) * ↑(2:ℕ) ≤ -0.4)).trans
    (rpow_le_rpow_of_nonpos (by linarith) h2 (by norm_num))

/-- Local product estimate in the units of the projected error recurrence. -/
lemma remainder (hm : p.possible B m) {b y z : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hy' : y ≤ p.G*√b + productBound p.n *
      (p.G * (m:ℝ)^(-0.225:ℝ) * p.H^2 + 2*p.H*(((p.n:ℝ)+1)*p.ε₁)))
    (hz' : z ≤ p.G * p.H) :
    2*p.s*y^2+2*p.s^2*(productBound p.n * z^2)^2 ≤
      p.s*p.C₃*b+p.s*p.C₃*p.H^4*p.err := by
  have hd : (p.n:ℝ)+1 ≤ productBound p.n :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hc : (100*productBound p.n*p.G)^20 = p.C₃ := by
    rw [Plan.C₃,productBound,← mul_assoc]
  have h := combine q.s_pos.le (by linarith only [q.H_ge] : 1 ≤ p.H) (by simp)
    hd q.G_ge hb (by positivity) q.ε₁_pos.le hy hz hy' hz'
  rw [hc] at h
  have hC := q.C₃_ge
  have hs := q.s_pos
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (add_le_add_left (q.degree_error hm) _) _) (by positivity)) _)

end Checks
end LogRank.TangentBudget

