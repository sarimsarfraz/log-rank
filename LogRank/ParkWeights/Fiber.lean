module
public import LogRank.ParkWeights.Gibbs
public import LogRank.DyadicPrice.Telescope

/-! Weighted decompositions restricted to a prescribed set of summands. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Weights
open Entropy Entropy.Law Finset Real
open scoped Classical

open LogRank.Dyadic

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Support restriction on both signals in a fixed ordered split. -/
def splits (S : Finset G) (h : G) := S.filter (fun a => h-a ∈ S)

def Supported (S : Finset G) (X : Law G) : Prop := ∀ x, 0 < X x → x ∈ S

def LossOn (w : Law G) (N : ℕ) (S : Finset G) (b : ℕ → ℝ) : Prop :=
  ∀ i < N, ∀ X : Law G, Supported S X → Two.loss X (w.walk (2^i)) ≤ b i

def factor (N : ℕ) (b : ℕ → ℝ) (R : ℝ) :=
  exp (R / (N:ℝ) + (∑ i ∈ range N, b i) / (N:ℝ))

variable {w : Law G} {N : ℕ} {S : Finset G} {b : ℕ → ℝ} {R : ℝ}

theorem k_sq (w : Law G) (N : ℕ) (a h : G) :
    k w N a (h-a)^2 = exp (price w N h - (price w N a + price w N (h-a))) := by
  rw [k,add_sub_cancel,sq,← exp_add]
  congr 1
  ring

/-- The divergence price on the right is measured at the actual total. -/
theorem restricted (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hl : LossOn w N S b) (h : G) :
    ∑ a ∈ splits S h, k w N a (h-a)^2 ≤ factor N b (D w h) := by
  simp only [k_sq,factor]
  refine masked_gibbs _ _ _ fun X hX => ?_
  have hs : Supported S X := fun a ha => (mem_filter.mp (hX a ha)).1
  have hu := sum_le_sum (s := range N) fun i hi => hl i (mem_range.mp hi) X hs
  rw [E_sub,E_const,← add_sub_assoc]
  exact (split_price hb hw hn X h).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)))

/-- A cap is needed only at totals with a supported decomposition. -/
theorem restricted_uniform (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hl : LossOn w N S b) (hr : ∀ a ∈ S, ∀ c ∈ S, D w (a+c) ≤ R) (h : G) :
    ∑ a ∈ S.filter (fun a => h-a ∈ S), k w N a (h-a)^2 ≤ factor N b R := by
  by_cases he : (splits S h).Nonempty
  · obtain ⟨a,ha⟩ := he
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    have hd := hr a ha _ hc
    rw [add_sub_cancel] at hd
    exact (restricted hb hw hn hl h).trans (exp_le_exp.mpr
      (add_le_add (div_le_div_of_nonneg_right hd (Nat.cast_nonneg _)) le_rfl))
  change ∑ a ∈ splits S h, _ ≤ _
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
  exact (exp_pos _).le

end LogRank.Park.Weights
