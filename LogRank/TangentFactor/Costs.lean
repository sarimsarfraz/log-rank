module
public import LogRank.TangentFactor.Growth

/-!
# Thresholds for dimension, regularization and conditioning
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune.Param
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {B L G A : ℕ} {C K : ℝ} {p : Param B}

lemma m_lower (hC : 0 ≤ C) (hm : p.needM C ≤ log p.m) :
    16*p.j ≤ (p.m:ℝ) ∧ multiplier C (2*p.D*p.j) p.e ≤ p.m := by
  have hd := p.d0
  have he := p.he
  have hp : 0 ≤ C*(2*p.D*p.j+1)*(1/p.e) := by positivity
  unfold needM at hm
  have ht := (le_add_of_nonneg_right hp).trans hm
  have hl : 0 < (p.m:ℝ) := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg _)
    rw [hz,log_zero] at ht
    linarith only [ht,p.j2]
  refine ⟨ht.trans (log_le_self hl.le),?_⟩
  unfold multiplier
  rw [← le_log_iff_exp_le hl]
  exact (show C*(2*p.D*p.j+1)/p.e = C*(2*p.D*p.j+1)*(1/p.e) by ring).trans_le
    ((le_add_of_nonneg_left (by positivity)).trans hm)

lemma log_precision (A : ℕ) (hm : 0 < (p.m:ℝ)) :
    log (2/(overlap p.m p.j A/16)) ≤ 32+(p.j:ℝ)^A*log p.m := by
  rw [show 2/(overlap p.m p.j A/16) = 32*(p.m:ℝ)^(p.j^A) by unfold overlap; field_simp; ring,
    log_mul (by norm_num) (by positivity),log_pow,Nat.cast_pow]
  gcongr
  exact log_le_self (by norm_num)

lemma z_nonneg (p : Param B) (A : ℕ) : 0 ≤ p.Z A := by
  have := log_natCast_nonneg p.m
  unfold Z
  positivity

lemma z_upper (A : ℕ) (hm : 0 < (p.m:ℝ)) :
    log (cut (overlap p.m p.j A) p.j)⁻¹ ≤ p.Z A ∧
      log (1/gap (overlap p.m p.j A) p.j) ≤ p.Z A := by
  have hj : (0:ℝ) < p.j := by linarith only [p.j2]
  have ht (a : ℝ) (ha : 0 < a) (ha' : a ≤ 8) :
      log ((overlap p.m p.j A/(a*p.j))⁻¹) ≤ p.Z A := by
    rw [show (overlap p.m p.j A/(a*p.j))⁻¹ = a*p.j*(p.m:ℝ)^(p.j^A) by
      unfold overlap; field_simp,log_mul (by positivity) (by positivity),log_pow,Nat.cast_pow]
    exact add_le_add ((log_le_self (by positivity)).trans
      (mul_le_mul_of_nonneg_right ha' hj.le)) le_rfl
  exact ⟨ht 8 (by norm_num) le_rfl,by rw [one_div]; exact ht 4 (by norm_num) (by norm_num)⟩

lemma exp_room (hk : 2 ≤ K) (hn : (4+2*p.Z A)*(1/p.e) ≤ log K) :
    2*p.Z A ≤ log K*p.D ∧ 4 ≤ K^p.e ∧ p.Z A ≤ K^p.e := by
  have hz := p.z_nonneg A
  have he := p.he
  rw [← mul_div_assoc,mul_one,div_le_iff₀ he] at hn
  have hh := hn.trans (mul_le_mul_of_nonneg_left p.ed (log_nonneg (by linarith only [hk])))
  rw [rpow_def_of_pos (by linarith only [hk] : 0 < K)]
  have hexp := Real.add_one_le_exp (log K*p.e)
  exact ⟨by linarith only [hh],by linarith only [hexp,hn,hz],by linarith only [hexp,hn,hz]⟩

lemma rank_cost (hk : 2 ≤ K) (hm : 0 < (p.m:ℝ))
    (hn : (4+2*p.Z A)*(1/p.e) ≤ log K) :
    ((cut (overlap p.m p.j A) p.j)⁻¹)^2 ≤ K^p.D := by
  have hj : (0:ℝ) < p.j := by linarith only [p.j2]
  have hpos : 0 < cut (overlap p.m p.j A) p.j := by unfold cut overlap; positivity
  rw [rpow_def_of_pos (by linarith only [hk] : 0 < K),← log_le_iff_le_exp (by positivity),
    log_pow,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (z_upper A hm).1 (by norm_num)).trans (exp_room hk hn).1

lemma loss_cost (hk : 2 ≤ K) (hm : 0 < (p.m:ℝ))
    (hn : (4+2*p.Z A)*(1/p.e) ≤ log K) :
    K^(p.e/5) + K^(2*p.e) + log (1/gap (overlap p.m p.j A) p.j) ≤ K^(3*p.e) := by
  have hk1 : 1 ≤ K := by linarith only [hk]
  have hk0 : 0 < K := by linarith only [hk]
  obtain ⟨_,h4,hz⟩ := exp_room hk hn
  have h₁ : K^(p.e/5) ≤ K^(2*p.e) :=
    rpow_le_rpow_of_exponent_le hk1 (by linarith only [p.he])
  have h₂ : log (1/gap (overlap p.m p.j A) p.j) ≤ K^(2*p.e) :=
    ((z_upper A hm).2.trans hz).trans
      (rpow_le_rpow_of_exponent_le hk1 (by linarith only [p.he]))
  rw [show 3*p.e = 2*p.e + p.e by ring,rpow_add hk0]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ K^(2*p.e)),
    (by positivity : 0 ≤ K^(2*p.e))]

end LogRank.TangentArity.Prune.Param


namespace LogRank.TangentArity.Prune.Param
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {B L G A : ℕ} {C K u : ℝ} {p : Param B}

lemma budget (hC : 0 ≤ C) (hk : 2 ≤ K) (hu : 0 < u)
    (hm : p.needM C ≤ log p.m) (hn : p.needK A L G ≤ log K) :
    Budget K p.D p.e C u (overlap p.m p.j A) (width u p.m p.j (A+4))
      (overlap p.m p.j (A+4)) p.j L G := by
  have hd := p.d0
  have he := p.he
  have hj := p.j2
  have hlog := log_natCast_nonneg p.m
  obtain ⟨hm₀,hm₁⟩ := m_lower hC hm
  have hm1 : 1 ≤ (p.m:ℝ) := by linarith only [hm₀,hj]
  have hmp : 0 < (p.m:ℝ) := zero_lt_one.trans_le hm1
  have hZ := p.z_nonneg A
  unfold needK at hn
  have hg : (2 + (2+p.j) + 2*(2*p.D) + 1/p.e)^G ≤ log K :=
    (le_add_of_nonneg_right (by positivity : 0 ≤
      (2+2*p.D*p.j+(p.j:ℝ)+1/p.e+(32+(p.j:ℝ)^A*log p.m))^L)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hn)
  have hl : (2+2*p.D*p.j+(p.j:ℝ)+1/p.e+(32+(p.j:ℝ)^A*log p.m))^L ≤ log K :=
    (le_add_of_nonneg_left (by positivity : 0 ≤
      (2 + (2+p.j) + 2*(2*p.D) + 1/p.e)^G)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hn)
  have hq : (4+2*p.Z A)*(1/p.e) ≤ log K :=
    (le_add_of_nonneg_left (by positivity)).trans hn
  have hw : overlap p.m p.j A ≤ 1 :=
    one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hm1) |>.trans (by norm_num)
  have hw0 : 0 < overlap p.m p.j A := by unfold overlap; positivity
  refine ⟨hk,p.hd,he,by linarith only [p.he'],hw0,hw,by unfold width; positivity,
    p.hj,rank_cost hk hmp hq,?_,?_,power_low p.hj hm₀ hu (exp_pos _).le hm₁,
    loss_cost hk hmp hq,power_loss p.hj hm₀⟩
  · have h₁ := log_nonneg (by linarith only [hj] : (1:ℝ) ≤ 2+p.j)
    have h₂ := log_nonneg (by linarith only [p.hd] : (1:ℝ) ≤ 2*(2*p.D))
    refine (pow_le_pow_left₀ (by positivity) ?_ G).trans hg
    linarith only [log_le_self (by positivity : (0:ℝ) ≤ 2+p.j),
      log_le_self (by positivity : (0:ℝ) ≤ 2*(2*p.D))]
  · have ht := log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith only [hw] :
      (1:ℝ) ≤ 2/(overlap p.m p.j A/16))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      (log_precision A hmp)) L).trans hl

end LogRank.TangentArity.Prune.Param

