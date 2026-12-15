module
public import LogRank.ScaleNumbers.Decay

/-! Compressing to the target degree with a slope raised by only 1 + 1/n. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

def raise (n : ℕ) := 1+1/(n:ℝ)

lemma one_raise (n : ℕ) : 1 ≤ raise n := le_add_of_nonneg_right (by positivity)

lemma near_degree {j : ℕ} (hn : 1 ≤ n) (hq : m*(n+1) ≤ q) (hj : q < j+m) :
    (q:ℝ) ≤ j*raise n := by
  have hx : m*n ≤ j := by rw [Nat.mul_add,Nat.mul_one] at hq; omega
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm : (m:ℝ) ≤ j/n := (le_div_iff₀ hn').mpr (by exact_mod_cast hx)
  rw [raise,mul_add,mul_one,← div_eq_mul_one_div]
  exact le_trans (by exact_mod_cast hj.le : (q:ℝ) ≤ j+m) (by linarith)

lemma compress_mono {S' ε' c' : ℝ} (h : Compress p q d z P S R ε c)
    (hr : 0 ≤ R) (hs : R ≤ S') (he : ε ≤ ε') (hc : c ≤ c') :
    Compress p q d z P S S' ε' c' := by
  intro X Z _ _ μ f e hz hf
  obtain ⟨ν,g,hn,hb,hg⟩ := h hz hf
  exact ⟨ν,g,hn.mono hc,hb.mono he,hg.mono le_rfl le_rfl le_rfl hr hs⟩

lemma shrink_size (h : Reserves s H) (hp : (p:ℝ) ≤ H) :
    (2+s.D+p+1/(2*base)+log (2/exp (-100*H)))^s.L ≤ log s.K := by
  rw [log_div (by norm_num) (exp_pos _).ne',log_exp]
  have hl := h.large
  have hr := h.inv_rate (r := 2*base) (by linarith only [s.hα,alpha_rate s])
  apply h.for_cut
  · linarith only [hl,log_nonneg (show (1:ℝ) ≤ 2 by norm_num),s.hd,
      Nat.cast_nonneg (α := ℝ) p,show (0:ℝ) ≤ 1/(2*base) by norm_num [base]]
  · linarith only [h.dim,hp,hl,hr,Major.two.log_le zero_lt_two]

/-- The inverse accuracy of the low-degree estimate is chosen after
bounding the raw coefficient. It does not change the output caps. -/
lemma shrink (h : Reserves s H) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hq : m*(n+1) ≤ q) (hpq : q ≤ p) (hp : (p:ℝ) ≤ H)
    (hz : 0 ≤ z) (hz' : z ≤ s.T^m)
    (hd : 1 ≤ d) (hd' : d+1 ≤ s.K^s.D) (hdp : d^p ≤ s.K^s.D)
    (hP : 1 ≤ P) (hS : 1 ≤ S) (hraw : Major (P*S^p) H) (hs : Major S u)
    (hu : 0 ≤ u) (hR : exp (2+u*raise n) ≤ R)
    (he : 0 < ε) (he' : ε ≤ 1) (hi : Major ((p+1:ℝ)/ε) H) :
    Compress p q d z P S R ε (s.K^(4*base)) := by
  have hr : s.α ≤ base := by linarith only [s.hα,alpha_rate s]
  have hb : s.a ≤ 2*base := by linarith only [s.ha1,s.ha0]
  have hr' : 6*s.α ≤ 2*base := by linarith only [s.hα,alpha_rate s]
  have hg := h.reg_size (by norm_num [base] : 0 < 2*base)
    (by norm_num [base] : 3*base ≤ 1) (by linarith only [hr])
    (by norm_num : (0:ℝ) ≤ 1) (by linarith only [h.large])
  have hx : 0 < (p+1:ℝ) := by positivity
  have hs' : S ≤ exp (u*raise n) := (hs.mono (le_mul_of_one_le_right hu (one_raise n))).le
  have heq : (p+1:ℝ)*(ε/(p+1)) = ε := mul_div_cancel₀ _ hx.ne'
  have hh : Compress p q d z P S (4*exp (u*raise n)) ((p+1:ℝ)*(ε/(p+1)))
      (s.K^(3*base)+log 2) := ScaleModel.compression (p := p) (m := m) s.reg s.multi s.hk s.hd hg.ha hg.hab hg.hb
    (h.for_rate (by linarith only [hr,s.hα])) (by simpa only [show (2:ℝ)+1 = 3 by norm_num] using hg.large)
    (shrink_size h hp) hd hd' hdp hpq (by nlinarith : m ≤ q) hP hS hs'
    (fun j hj => (hs.pow q).le.trans (by
      rw [← exp_nat_mul]
      rw [mul_comm u,← mul_assoc]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (near_degree hn hq hj) hu)))
    (div_pos he hx) (heq.le.trans he') (exp_pos _)
    (exp_le_one_iff.mpr (by linarith only [h.large])) (squeeze h hb)
    (rpow_le_one_of_one_le_of_nonpos s.hk' (by linarith only [s.hα]))
    (tail_sum h hp hr' hraw)
    (moment_tail h hp hm hz hz' hraw (by rw [inv_div]; exact hi))
  have hsum := (Major.scale s.hk0 (3*base)).add_same
    ((Major.one.mono (mul_nonneg (log_nonneg s.hk') (by norm_num [base] : (0:ℝ) ≤ 3*base))).smaller
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (Major.two.log_le zero_lt_two))
  have hcost : s.K^(3*base)+log 2 ≤ s.K^(4*base) :=
    hsum.le_pow s.hk0 (by linarith only [h.enough hr,h.large])
  have hR' : 4*exp (u*raise n) ≤ R := ((four_major.mul (Major.exp_self _)).le.trans hR)
  intro X Z _ _ μ f e hz hf
  exact compress_mono (p := p) (q := q) (d := d) (z := z) (P := P) (S := S)
    (R := 4*exp (u*raise n)) (ε := (p+1:ℝ)*(ε/(p+1))) (c := s.K^(3*base)+log 2)
    hh (by positivity) hR' heq.le hcost hz hf

end LogRank.ScaleNumbers
