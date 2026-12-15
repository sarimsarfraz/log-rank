module

public import LogRank.ScaleTransfer.Comparison
public import LogRank.CubePower.Strings
public import LogRank.CubePower.Cut
public import LogRank.CubeJets.Polar

/-!
# Testing a shared label against independent labels

A small probability in the independent experiment is incompatible with a
successful test on the shared label if the information budget is too low.
A spectral cut converts a directional approximation into such a test.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U W : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype W]
  [DecidableEq V] [DecidableEq U] {μ : Law X}

namespace Comparison

lemma measured_binary {p q : Law Bool} {b : ℝ} (ha : p.AC q)
    (hp : 1/2 ≤ p true) (hq : q true ≤ exp (-b)) (hb : 0 ≤ b) :
    b/2 - log 2 ≤ p.KL q := by
  have hp' : 0 < p true := lt_of_lt_of_le (by norm_num) hp
  have hh := p.H_le_log_card univ (fun _ _ => mem_univ _)
  simp only [Law.H,Law.E,Fintype.sum_bool,card_univ,Fintype.card_bool,Nat.cast_ofNat] at hh
  have hq' := log_le_log (ha _ hp') hq
  rw [log_exp] at hq'
  have hn := log_nonpos (q.nn false) (q.le_one false)
  simp only [Law.KL,Law.E,Fintype.sum_bool]
  linarith only [hh,mul_le_mul_of_nonneg_left hq' hp'.le,
    mul_nonpos_of_nonneg_of_nonpos (p.nn false) hn,mul_le_mul_of_nonneg_right hp hb]

variable (s : Signal μ V) (t : Signal μ U)

lemma projection_lower {G : Mat (V × U)} {b : ℝ} (hs : Gᵀ = G) (hi : G*G = G)
    (hb : 0 ≤ b)
    (hx : 1/2 ≤ μ.E (fun x => quad G (prodVec (s.v x) (t.v x))))
    (hy : μ.E (fun y => μ.E (fun x => quad G (prodVec (s.v x) (t.v y)))) ≤ exp (-b)) :
    b/2 - log 2 ≤ s.II t := by
  let M := yesNo G hs hi
  let p := (s.prod t).ensemble
  let q := (s.independent t).ensemble
  have hh : 1/2 ≤ M.law p.state true := by
    change 1/2 ≤ M.mass _ true
    rw [M.test_eq]
    exact hx
  have hl : M.law q.state true ≤ exp (-b) := by
    change M.mass _ true ≤ exp (-b)
    rw [M.test_eq]
    exact (samples_bool μ (fun x y => quad G (prodVec (s.v x) (t.v y)))).le.trans hy
  rw [← s.rel_eq t]
  exact (measured_binary (M.law_ac (s.ac t)) hh hl hb).trans (M.dpi (s.ac t))

lemma cut_response {Y : Matrix W V ℝ} {G P : Mat V} {L θ : ℝ} {v : V → ℝ}
    (hg : Cut (Yᵀ * Y) (θ^2) G) (hp : Small P)
    (hL : 0 ≤ L) (hθ : 0 < θ) (hlt : L*θ ≤ 1/16) (hv : v ⬝ᵥ v = 1)
    (h : ∀ w, |v ⬝ᵥ (P *ᵥ w)| ≤ vnorm w / 16 + L * vnorm (Y *ᵥ w)) :
    2 * (v ⬝ᵥ (P *ᵥ v)) - 5/4 ≤ quad G v := by
  let w := (1-G) *ᵥ v
  have hw : vnorm w ≤ 1 := by
    rw [vnorm_iff zero_le_one, one_pow]
    exact ((effect_norm hg.effect_low) v).trans_eq hv
  have hy : vnorm (Y *ᵥ w) ≤ θ := by
    rw [vnorm_iff hθ.le,← quad_gram]
    have he := hg.low v
    rw [quad_compress,quad_smul,quad_one,hv,mul_one] at he
    exact he
  have hl : v ⬝ᵥ (P *ᵥ w) ≤ 1/8 :=
    (le_abs_self _).trans ((h w).trans (by linarith [mul_le_mul_of_nonneg_left hy hL]))
  have hu : 2 * (v ⬝ᵥ (P *ᵥ (G *ᵥ v))) ≤ 1 + quad G v := by
    have hn := dot_nn (v - (P *ᵥ (G *ᵥ v)))
    rw [dot_sub_sq,hv] at hn
    have he := hp (G *ᵥ v)
    rw [project_norm hg.symm hg.idem] at he
    linarith only [hn,he]
  unfold w at hl
  rw [sub_mulVec, one_mulVec, mulVec_sub, dotProduct_sub] at hl
  linarith only [hu,hl]

/-- A fixed linear readout Y detects the correlation if each true vector
admits a short approximate adjoint representation after preconditioning. -/
lemma directional {Y : Matrix W (V × U) ℝ} {P : Mat (V × U)} {L θ b : ℝ}
    (hp : Small P) (hL : 0 ≤ L) (hθ : 0 < θ) (hlt : L*θ ≤ 1/16)
    (hb : 0 ≤ b)
    (htrue : 7/8 ≤ μ.E (fun x => let v := prodVec (s.v x) (t.v x)
                               v ⬝ᵥ (P *ᵥ v)))
    (hread : ∀ x, 0 < μ x → ∀ w, |prodVec (s.v x) (t.v x) ⬝ᵥ (P *ᵥ w)| ≤
      vnorm w / 16 + L * vnorm (Y *ᵥ w))
    (hind : μ.E (fun y => μ.E (fun x =>
      vnorm (Y *ᵥ prodVec (s.v x) (t.v y)) ^ 2)) ≤ θ^2 * exp (-b)) :
    b/2 - log 2 ≤ s.II t := by
  obtain ⟨G,hg⟩ := cut_exists (gram_psd Y) (sq_nonneg θ)
  refine projection_lower s t hg.symm hg.idem hb ?_ ?_
  · let v x := prodVec (s.v x) (t.v x)
    have hu := μ.E_mono (f := fun x => 2 * (v x ⬝ᵥ (P *ᵥ v x)) - 5/4)
      (g := fun x => quad G (v x)) fun x hx =>
        cut_response hg hp hL hθ hlt ((s.prod t).unit x hx) (hread x hx)
    rw [Law.E_sub, Law.E_mul_left, Law.E_const] at hu
    change 7/8 ≤ μ.E (fun x => v x ⬝ᵥ (P *ᵥ v x)) at htrue
    change 1/2 ≤ μ.E (fun x => quad G (v x))
    linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hθ)
  rw [← Law.E_mul_left]
  refine le_trans (μ.E_mono fun y _ => ?_) hind
  rw [← Law.E_mul_left]
  refine μ.E_mono fun x _ => ?_
  rw [vnorm_sq, ← quad_gram, ← quad_smul]
  exact hg.high _

end Comparison
end LogRank.ScaleTransfer
