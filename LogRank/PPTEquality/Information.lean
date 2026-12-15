module
public import LogRank.PPTEquality.Gap

/-! Information needed to keep two uniform labels equal at least half of the time. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


open Sim

lemma diagonal_info {μ : Law X} {p : Law (X × X)}
    {n : ℕ} (hn : 4 ≤ n) (hμ : ∀ x, μ x ≤ 1/(2:ℝ)^n)
    (hc : Coupling μ p) (hm : p.E mismatch ≤ 1/2) :
    (n:ℝ) * log 2 ≤ 4*info μ p := by
  let m := (2:ℝ)^n
  have h₁ : 1 ≤ m := one_le_pow₀ (by norm_num)
  have h₀ := zero_lt_one.trans_le h₁
  have hnn (z : X × X) : 0 ≤ tilt μ m z := mul_nonneg (mul_nonneg (μ.nn _) (μ.nn _))
    (by split <;> positivity)
  have he := p.log_sum _ hnn (fun _ => tilt_pos hc h₀)
  obtain ⟨x,hx⟩ := p.exists_pos
  have ht := (tilt_pos hc h₀ hx).trans_le (single_le_sum (fun j _ => hnn j) (mem_univ x))
  rw [log_tilt hc h₀] at he
  have hh := log_le_log ht ((tilt_sum h₁ hμ).trans (sub_le_self _ (by positivity)))
  have hs := mul_le_mul_of_nonneg_right hm (log_nonneg h₁)
  have hp := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ n by exact_mod_cast hn)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [show log m = (n:ℝ)*log 2 from log_pow _ _] at he hs
  linarith only [he,hh,hp,hs]

def uniform (n : ℕ) : Law (bits n) := flat univ univ_nonempty

lemma uniform_le (n : ℕ) (x : bits n) : uniform n x ≤ 1/(2:ℝ)^n := by
  simpa only [uniform,card_univ,bits_card,Nat.cast_pow,Nat.cast_ofNat] using
    flat_le (S := univ) univ_nonempty x

variable [DecidableEq I] [DecidableEq J] {n : ℕ}
    {ρ : bits n → State I} {σ : bits n → State J} {T : Mat (I × J)} {γ : ℝ}

lemma positive_cost (hp : ProductBound) (hn : 1 ≤ n) (hγ : 0 < γ) (hd : Decides same ρ σ T γ) :
    0 < log (Fintype.card I) * log (Fintype.card J) := by
  obtain ⟨p,hc,hm,hi⟩ := coupling hp hd (uniform n) (by positivity : 0 < γ/8)
  have hm' : p.E mismatch ≤ 1/16 :=
    le_of_mul_le_mul_left (by linarith only [hm]) (by positivity : 0 < 2*γ)
  have hs : 2 ≤ 2^n := by simpa using (Nat.pow_le_pow_right (by norm_num : 0 < 2) hn)
  have he := info_lower hs (μ := uniform n) (fun i => by simpa using uniform_le n i) hc hm'
  have hg : 0 < log ((2^n:ℕ):ℝ) := log_pos (by exact_mod_cast (show 1 < 2^n from hs))
  have hp' : 0 < info (uniform n) p := by linarith only [hg,he]
  exact (lt_div_iff₀ (by positivity)).mp (hp'.trans_le hi) |>.trans_eq' (zero_mul _)

end LogRank.PPT.EqComm
