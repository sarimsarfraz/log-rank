module
public import LogRank.ScaleCuts.Complex
public import LogRank.ScaleCuts.Size

/-! Uniform transfer on any remaining set of bad real inputs. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

lemma multiplier_ge (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 < a) :
    1 ≤ multiplier C D a := one_le_exp_iff.mpr (div_nonneg
      (mul_nonneg hC (by linarith)) ha.le)

lemma multiplier_mono {C' : ℝ} (hC : C ≤ C') (hD : 1 ≤ D) (ha : 0 < a) :
    multiplier C D a ≤ multiplier C' D a := by
  unfold multiplier
  gcongr

lemma multiplier_add (C D a : ℝ) (H : ℝ) :
    multiplier (C+H) D a = multiplier C D a * multiplier H D a := by
  rw [multiplier,multiplier,multiplier,add_mul,add_div,exp_add]

lemma multiplier_step (C : ℝ) (hD : 1 ≤ D) (ha : 0 < a) (ha' : a ≤ 1) :
    2 * (8 * multiplier C D a) ≤ multiplier (C+16) D a := by
  have h : 16 ≤ multiplier 16 D a := by
    have hh : 16 ≤ 16*(D+1)/a := (le_div_iff₀ ha).mpr (by linarith)
    unfold multiplier
    linarith only [hh,add_one_le_exp (16*(D+1)/a)]
  rw [multiplier_add]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ multiplier C D a from (exp_pos _).le)]

def pulse (A : Matrix Z (U × V) ℝ) (u : U → ℝ) (v : V → ℝ) : ℝ :=
  vnorm (A *ᵥ prodVec u v)

lemma pulse_scale (r : ℝ) (hr : 0 ≤ r) :
    pulse (r • A) u v = r * pulse A u v := by
  rw [pulse,smul_mulVec,vnorm_scale,abs_of_nonneg hr]
  rfl

lemma hit (h : LinearTransfer C L) (hC : 0 ≤ C) (hk : 2 ≤ K) (hD : 1 ≤ D)
    (hR : 4 ≤ R) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : (2+D+1/a+log (2*R))^L ≤ log K)
    (hu : (Fintype.card U:ℝ) ≤ K^D) (hv : (Fintype.card V:ℝ) ≤ K^D)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hA : Bound A R)
    (μ : Law X) (w : X → U → ℝ) (v : X → V → ℝ)
    (hw : ∀ x, 0 < μ x → vnorm (w x) ≤ 1 ∧ vnorm (v x) ≤ 1 ∧
      8 * multiplier C D a < pulse A (w x) (v x)) :
    ∃ v' : V → ℝ, vnorm v' ≤ 1 ∧ exp (-(K^(a/3))) <
      μ.prob (fun x => 8 < pulse A (w x) v') := by
  let m := 8 * multiplier C D a
  have hm : 1 ≤ m := by unfold m; linarith [multiplier_ge hC hD ha]
  have hm₀ : 0 < m := by linarith
  have hs : Bound (m⁻¹ • A) R := by
    intro z
    rw [smul_mulVec,vnorm_scale,abs_of_pos (inv_pos.mpr hm₀)]
    exact (mul_le_of_le_one_left (vnorm_nn _) (inv_le_one_of_one_le₀ hm)).trans (hA _)
  have hr (x) (hx : 0 < μ x) : vnorm (w x) ≤ 1 ∧ vnorm (v x) ≤ 1 ∧
      1 ≤ pulse (m⁻¹ • A) (w x) (v x) := by
    obtain ⟨h₁,h₂,h₃⟩ := hw x hx
    refine ⟨h₁,h₂,?_⟩
    rw [pulse_scale _ (inv_pos.mpr hm₀).le,inv_mul_eq_div,one_le_div hm₀]
    exact h₃.le
  obtain ⟨v',hv',he⟩ := h hk hD hR ha ha' zero_lt_one le_rfl
    (by rwa [div_one]) hu hv hz μ _ w v hs hr
  refine ⟨v',hv',he.trans_le (μ.prob_mono fun x hx => ?_)⟩
  change 1 * exp (-C*(D+1)/a) < pulse (m⁻¹ • A) (w x) v' at hx
  rw [one_mul,neg_mul,neg_div,exp_neg,pulse_scale _ (inv_pos.mpr hm₀).le,
    inv_mul_eq_div,lt_div_iff₀ hm₀] at hx
  have hn : (exp (C*(D+1)/a))⁻¹ * m = 8 := by
    unfold m multiplier
    rw [mul_left_comm,inv_mul_cancel₀ (exp_pos _).ne',mul_one]
  exact hn.symm.trans_lt hx

end LogRank.ScaleCuts
