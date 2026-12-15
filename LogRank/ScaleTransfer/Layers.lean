module

public import LogRank.ScaleTransfer.Dimensions

/-!
# Choosing a level

Grow the cap geometrically until the next upper bound is available.
The Hilbert case needs only the initial level.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}

structure Operators (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (K D R : ℝ) (S : ℕ) : Prop where
  left : (Fintype.card H:ℝ) ≤ K^D
  right : (Fintype.card G:ℝ) ≤ K^D
  second : logCard Y.J ≤ S
  output : logCard N.J ≤ S
  op : Bound C R
  ybound : ∀ j, Bound (Y.B j) R
  nbound : ∀ j, Bound (N.B j) R

lemma Operators.witness (o : Operators N Y C K D R S) (hr : 0 ≤ R)
    (hw : N.adm (product w)) : vnorm (Cᵀ *ᵥ product w) ≤ R :=
  (bound_tr o.op hr _).trans (mul_le_of_le_one_right hr hw.1)

def selectedLevel (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (Z : H × G → ℝ) (τ F d : ℝ) (j : ℕ) :=
  levelScore τ F j ≤ topValue N Y C l Z (d*F^j) ∧
    (topValue N Y C l Z (d*F^(j+1)) ≤ (F/gap)*topValue N Y C l Z (d*F^j) ∨
      Hilbert N Y)

namespace Regime

variable (r : Regime K D R e τ F d S J u q n)

include r

lemma alpha_lower (j : ℕ) : d ≤ d*F^j :=
  le_mul_of_one_le_right r.tol.le (one_le_pow₀ r.slack_unit)

lemma alpha_pos (j : ℕ) : 0 < d*F^j := r.tol.trans_le (r.alpha_lower j)

lemma level_lower (j : ℕ) : τ ≤ levelScore τ F j :=
  le_mul_of_one_le_right r.signal.le (one_le_pow₀ ((one_le_div gap_pos).mpr r.slack))

lemma level_pos (j : ℕ) : 0 < levelScore τ F j := r.signal.trans_le (r.level_lower j)

lemma layer_step {h : ℕ → ℝ} (h₀ : τ ≤ h 0)
    (hh : h (J+1) ≤ R) (he : R < levelScore τ F (J+1)) :
    ∃ j : Fin (J+1), levelScore τ F j ≤ h j ∧ h (j.val+1) ≤ (F/gap) * h j := by
  by_contra! hc
  have hi (j : ℕ) (hj : j ≤ J+1) : levelScore τ F j ≤ h j := by
    induction j with
    | zero => simpa [levelScore] using h₀
    | succ j ih =>
      have hx := ih (by omega)
      have hu := hc ⟨j,hj⟩ hx
      have hb := mul_le_mul_of_nonneg_left hx (div_pos r.slack_pos gap_pos).le
      rw [levelScore,pow_succ',mul_left_comm]
      exact hb.trans hu.le
  exact he.not_ge ((hi (J+1) le_rfl).trans hh)

lemma select_level (hz : vnorm Z ≤ R)
    (he : R < levelScore τ F (J+1) ∨ Hilbert N Y)
    (h₀ : τ ≤ topValue N Y C l Z d) :
    ∃ j : Fin (J+1), selectedLevel N Y C l Z τ F d j := by
  rcases he with h|h
  · let v := fun j : ℕ => topValue N Y C l Z (d*F^j)
    have hv : τ ≤ v 0 := by simpa [v] using h₀
    have hr : v (J+1) ≤ R := top_bound _ _ _ _ (r.alpha_pos _).le hz
    obtain ⟨j,hj,hk⟩ := r.layer_step hv hr h
    exact ⟨j,hj,Or.inl hk⟩
  refine ⟨0,?_,Or.inr h⟩
  simpa [levelScore] using h₀

lemma selection_ready {x : H → ℝ} {y : G → ℝ} (o : Operators N Y C K D R S)
    (he : R < levelScore τ F (J+1) ∨ Hilbert N Y)
    (hx : feasible N C (family l) d x) (hy : Y.adm y)
    (hw : N.adm (product w)) (hh : τ ≤ |product w ⬝ᵥ (C *ᵥ prodVec x y)|) :
    ∃ j : Fin (J+1), selectedLevel N Y C l (Cᵀ *ᵥ product w) τ F d j := by
  apply r.select_level (o.witness r.radius.le hw) he
  rw [← response_pull] at hh
  exact hh.trans ((abs_reward hy _ _).trans (le_top _ _ r.tol.le hx))

end Regime

end LogRank.ScaleTransfer.Coord
