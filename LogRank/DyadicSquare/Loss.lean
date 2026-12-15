module
public import LogRank.DyadicSquare.Truncate
public import LogRank.DyadicNoise.Main

/-!
# The quantitative cost of omissions and replacement
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N T r : ℕ} {ε A B L : ℝ} {u v : G → ℝ}

lemma Minimum.defect_le (h : Minimum p w N T ε)
    (hn : 1 ≤ N) (ht : 1 ≤ T) (he : 0 ≤ ε) (hd : ∀ b, 0 < p b → D w b ≤ A) :
    defect p w N ≤ ε * topTime N * A := by
  refine E_le_of_forall_le _ fun b hb => ?_
  exact (h.pointwise hn ht he b).trans
    (mul_le_mul_of_nonneg_left (hd b (tilt_pos_iff.mp hb)) (by positivity))

lemma Minimum.defect_scale (h : Minimum p w N T (1/L^10)) (hr : 2 ≤ r)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r)
    (hp : ∀ a, 0 < p a → 1 / (2 * (r:ℝ))^2 ≤ p a)
    (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L) (htop : (topTime N : ℝ) ≤ L)
    (hn : 1 ≤ N) (ht : 1 ≤ T) :
    defect p w N ≤ 48 / L^8 := by
  have h₀ : 0 < L := by linarith
  have hd := (h.support_bounds hr hs hp hL htop hn ht).1
  calc
    _ ≤ 1/L^10 * topTime N * (48 * log (2 * (r:ℝ))) := h.defect_le hn ht (by positivity) hd
    _ ≤ 1/L^10 * L * (48 * L) := by
      have hz : 0 ≤ log (2 * (r:ℝ)) := by linarith [log_two_le r (by omega)]
      gcongr
    _ = _ := by field_simp

lemma defect_far (hd : defect p w N ≤ 48 / L^8) :
    pairMass (tilt p w N) (fun a b => 1/2 < |k w N a b - 1|) ≤ 192 / L^8 := by
  refine (far_mass _ _ _).trans ((mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
  ring

theorem SplitBound.truncation (hf : SplitBound p w N B) (hB : 0 < B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a)
    (hv : ∀ h, (∑ a, k w N a (h-a) * u a * u (h-a)) = v h)
    (hd : defect p w N ≤ 48 / L^8) :
    (∑ h, ((∑ a ∈ shortList p w N h, u a * u (h-a)) - v h)^2) ≤ 192 * B / L^8 := by
  refine (hf.truncate hB hu hv).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)) hB.le).trans_eq ?_)
  ring

end LogRank.Dyadic
