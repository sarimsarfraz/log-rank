module
public import LogRank.ScaleNumbers.Bounds

/-! The self-correction estimate from a raw norm bound and a single precision inequality. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

theorem Reserves.plan (h : Reserves s H) {A : Allowance}
    (hp : 1 ≤ p) (hp' : (p:ℝ) ≤ H) (hd : 1 ≤ d) (he : 1 ≤ e) (hz : 1 ≤ z)
    (hP : 1 ≤ P) (hS : 1 ≤ S) (hB : 1 ≤ B)
    (ht : 0 < t) (ht' : t⁻¹*s.T ≤ 1) (ht'' : e*t⁻¹ ≤ s.T^2)
    (hR : 4 ≤ R) (hr : Major R H) (hθ : θ ≤ 1)
    (hδ : 0 < δ) (hi : Major δ⁻¹ H) (hδ' : δ ≤ θ/4)
    (hx : 2*d^p+1 ≤ s.K^s.D) (hy : 2*e ≤ s.K^s.D)
    (hh : d^p*e ≤ s.K^s.D) (hv : d^p*z ≤ s.K^s.D)
    (hraw : (P*S^p)*(P*S^p) ≤ R) (h4 : 4*((s.M*B)*(P*S^p*4)) ≤ R)
    (hc : 8*δ ≤ precision s.C s.D R s.ξ (θ/4) p 1)
    (ha : p+p ≤ A.q) (hu : responseWidth p d ≤ A.d) (hw : 2*t ≤ A.e)
    (hf : responseCap p A.q (s.M*B) (s.M*P) ≤ A.P)
    (hg : responseSlope p S ≤ A.S) (hj : padFactor A.q*(P+B*P) ≤ A.P) :
    WeakPlan s A p d e z P S B t R θ δ := by
  have hl := h.large
  have hθ' : 0 < θ/4 := hδ.trans_le hδ'
  have h₁ : Major (θ/4)⁻¹ H := hi.smaller (by positivity) (one_div_le_one_div_of_le hδ hδ' |>
    fun e => by simpa only [one_div] using e)
  have h₂ := h.cut_size (Nat.cast_nonneg p) zero_le_one hp' (by linarith only [hl])
    hR hθ' (by linarith only [hθ]) (hr.mono (by linarith only [hl])) (h₁.mono (by linarith only [hl]))
  have hM := s.hm
  have hm : 0 < s.M*B := by positivity
  have hop : 0 < P*S^p := by positivity
  have hreg := h.reg_size (by norm_num [base] : 0 < base)
    (by norm_num [base] : 2*base ≤ 1) (by linarith only [alpha_rate s,s.hα])
    (by norm_num : (0:ℝ) ≤ 3) (by linarith only [hl])
  exact ⟨hp,hd,he,hz,hP,hS,hB,ht,hδ,hδ',ht',ht'',
    h.cover (by linarith only [hR]) (hr.mono (by linarith only [hl])),h₂,hh,hv,hraw,h.list hp',
    h.pair_size hR hr hδ (by linarith only [hθ,hδ']) hi ht (zero_le_one.trans he) hx hy ht'' h4,
    h.mean_loss hm.le hop.le h4 hr hδ hi,h.weak_restrict hm hop h4 hr hδ hi,hc,hreg,
    h.reg_cost,h.act_cost,h.for_rate (by linarith only [alpha_rate s,s.hα]),
    h.stable hop.le hraw hr hδ hi hδ',ha,hu,hw,hf,hg,hj⟩

end LogRank.ScaleNumbers
