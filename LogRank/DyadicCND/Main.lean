module
public import LogRank.DyadicCND.Obstruction
public import LogRank.DyadicCND.Walsh
public import LogRank.DyadicCND.Cuts
public import LogRank.DyadicCND.Positive

/-!
# Negative type implies the signed square obstruction

Negative type is an explicit extra assumption on the price. Neither the
full-support hypothesis nor the stationarity identity is used to infer it.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem negative_iff_cut {d : G → ℝ} (hg : ∀ x : G, x + x = 0) (h₀ : d 0 = 0) :
    NegativeType d ↔ CutPrice d := ⟨fun hd => hd.cuts hg h₀, CutPrice.negative⟩

theorem NegativeType.tests {w : Law G} {N : ℕ} (hd : NegativeType (price w N))
    (hg : ∀ x : G, x + x = 0) (p : Law G) :
    KernelPositive p w N ∧ SplitSandwich p w N := by
  have hc := hd.cuts hg (price_zero w N)
  exact ⟨hc.positive p, hc.sandwich p⟩

variable {f : G → Bool} {w : Law (freq f)} {N T r : ℕ} {B L : ℝ}

theorem signed_cnd (hG : ∀ x : G, x + x = 0) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hd : NegativeType (price w N)) :
    1 - (1 / Z (spectrum f) w N)^2 ≤ 4 * B * √(defect (spectrum f) w N) := by
  obtain ⟨hk,hs⟩ := hd.tests (freq_binary hG f) (spectrum f)
  exact signed_obstruction hG hB hf hk hs

theorem signed_cnd_scale
    (hG : ∀ x : G, x+x = 0) (h : Minimum (spectrum f) w N T (1/L^10))
    (hr : 2 ≤ r) (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hd : NegativeType (price w N)) :
    1 - (1 / Z (spectrum f) w N)^2 ≤ 28 * B / L^4 := by
  obtain ⟨hk,hsw⟩ := hd.tests (freq_binary hG f) (spectrum f)
  exact signed_obstruction_scale hG h hr hs hL hl htop hn ht hB hf hk hsw

end LogRank.Dyadic

#print axioms LogRank.Dyadic.cross_obstruction
#print axioms LogRank.Dyadic.signed_obstruction
#print axioms LogRank.Dyadic.signed_obstruction_scale
#print axioms LogRank.Dyadic.negative_iff_cut
#print axioms LogRank.Dyadic.NegativeType.tests
#print axioms LogRank.Dyadic.signed_cnd
#print axioms LogRank.Dyadic.signed_cnd_scale
