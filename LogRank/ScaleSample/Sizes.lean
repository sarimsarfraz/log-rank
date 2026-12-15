module

public import LogRank.ScaleSample.Window

/-!
# Common scalar bounds for geometric and single-level transfer
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

/-- At zero exponent the common expressions reduce to the one-level
choice, using the convention that division by zero gives zero. -/
structure Sizes (D R e ξ τ m : ℝ) : Prop where
  dim : 1 ≤ D
  op : 4 ≤ R
  prob : 0 < e
  prob_le : e ≤ 1
  expo : 0 ≤ ξ
  expo_le : ξ ≤ 1
  signal : 0 < τ
  signal_le : τ ≤ 1
  base : 2 ≤ m
  dim_le : D + 1 ≤ m
  inv : 1/e ≤ m
  exponent : 1 + 1/ξ ≤ m
  ratio : log (R/τ) ≤ m

variable {D R e ξ τ m q : ℝ}

lemma sizes (hd : 1 ≤ D) (hr : 4 ≤ R) (he : 0 < e) (he' : e ≤ 1)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1) (ht : 0 < τ) (ht' : τ ≤ 1) (hq : 0 ≤ q) :
    let m := 2 + D + q + 1/e + 1/ξ + log (2*R/τ)
    Sizes D R e ξ τ m ∧ q ≤ m := by
  have hp : 0 < R := by linarith
  have hh := log_nonneg ((one_le_div ht).mpr (by linarith : τ ≤ R))
  have hl : log (R/τ) ≤ log (2*R/τ) := log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by linarith) ht.le)
  have hi : 0 ≤ 1/e := by positivity
  have hy : 0 ≤ 1/ξ := by positivity
  dsimp only
  refine ⟨⟨hd,hr,he,he',hx,hx',ht,ht',?_,?_,?_,?_,?_⟩,?_⟩ <;> linarith

namespace Sizes

lemma rp (h : Sizes D R e ξ τ m) : 0 < R := by linarith only [h.op]
lemma mp (h : Sizes D R e ξ τ m) : 0 < m := by linarith only [h.base]

lemma tr (h : Sizes D R e ξ τ m) : τ ≤ R := by linarith only [h.op,h.signal_le]

lemma log_ratio (h : Sizes D R e ξ τ m) : 0 ≤ log (R/τ) :=
  log_nonneg ((one_le_div h.signal).mpr h.tr)

lemma log_R (h : Sizes D R e ξ τ m) : log R ≤ m := by
  refine (log_le_log h.rp ?_).trans h.ratio
  exact (le_div_iff₀ h.signal).mpr (mul_le_of_le_one_right h.rp.le h.signal_le)

lemma log_signal (h : Sizes D R e ξ τ m) : log (1/τ) ≤ m := by
  have ht := h.signal
  exact (log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by linarith only [h.op] : 1 ≤ R) ht.le)).trans h.ratio

lemma exponent_lb (h : Sizes D R e ξ τ m) : 1 ≤ 1 + 1/ξ :=
  le_add_of_nonneg_right (div_nonneg zero_le_one h.expo)

end Sizes

lemma window_choice (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1/1000 ∧ ∃ L : ℕ,
      ∀ {K e m : ℝ}, 2 ≤ K → 2 ≤ m → 0 < e → 1/e ≤ m →
      m^L ≤ log K → ∃ S : ℕ, Window n K e m c S := by
  let c : ℝ := 1/(2000*(n+1:ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hn : c*(2*n:ℝ) ≤ 1/256 := by
    dsimp [c]
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (10^100/c) (by norm_num : (1:ℝ)<2)
  have ha' : 10^100 ≤ c*2^a := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp ha |>.le
  refine ⟨c,hc,?_,(a+4)*2,fun hk hm he hi => range_window hk hm he hi hc ha' hn⟩
  dsimp [c]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) n]

end TransferSize
end LogRank.ScaleTransfer.Coord
