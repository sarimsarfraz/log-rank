module
public import LogRank.DyadicNoise.Basic
public import LogRank.ParkFiber.Main
public import LogRank.ParkWalk.Small

/-! Telescoping the two-mark divergence over dyadic walks. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {w : Law G} {N : ℕ}

lemma E_price_pair (w X : Law G) (N : ℕ) (h : G) :
    X.E (fun a => price w N a + price w N (h-a)) =
      (∑ i ∈ range N, X.E fun a =>
        D (w.walk (2^i)) a + D (w.walk (2^i)) (h-a)) / (N:ℝ) := by
  simp only [price,div_eq_mul_inv,E_add,E_mul_right,E_sum_finset,sum_add_distrib,add_mul]

/-- Every input law is allowed. The same law is used at all scales. -/
theorem split_price (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (X : Law G) (h : G) :
    X.H + price w N h - X.E (fun a => price w N a + price w N (h-a)) ≤
      D w h / N + (∑ i ∈ range N, Park.Two.loss X (w.walk (2^i))) / (N:ℝ) := by
  let d := fun i : ℕ => D (w.walk (2^i)) h
  have aux (i : ℕ) :
      X.H + d i - X.E (fun a => D (w.walk (2^i)) a + D (w.walk (2^i)) (h-a)) ≤
        d i - d (i+1) + Two.loss X (w.walk (2^i)) := by
    have ht := fixed_sum hb _ (dyadic_pos hw i) X h
    unfold d Two.loss Two.observation
    rw [walk_double]
    linarith only [ht]
  have hsum := sum_le_sum (s := range N) (fun i _ => aux i)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_add_distrib,sum_range_sub'] at hsum
  have h0 : d 0 = D w h := by simp [d]
  rw [h0] at hsum
  have he : 0 ≤ d N := D_nonneg (dyadic_pos hw N) h
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [E_price_pair,price]
  change X.H + (∑ i ∈ range N, d i) / (N:ℝ) - _ ≤ _
  field_simp
  linarith only [hsum,he]

end LogRank.Dyadic
