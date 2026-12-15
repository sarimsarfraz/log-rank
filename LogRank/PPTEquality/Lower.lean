module
public import LogRank.PPTEquality.Information

/-! A qubit product lower bound proportional to the input length and squared advantage. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


open Sim

variable [DecidableEq I] [DecidableEq J] {n a b : ℕ}
    {ρ : bits n → State I} {σ : bits n → State J} {T : Mat (I × J)} {γ : ℝ}

omit [DecidableEq I] in
lemma qubit_log {a : ℕ} (ha : Fintype.card I = 2^a) : log (Fintype.card I) = (a:ℝ)*log 2 := by
  rw [ha,Nat.cast_pow,Nat.cast_ofNat,log_pow]

lemma positive_length (hp : ProductBound) (hn : 1 ≤ n)
    (ha : Fintype.card I = 2^a) (hb : Fintype.card J = 2^b)
    (hγ : 0 < γ) (hd : Decides same ρ σ T γ) : 1 ≤ a ∧ 1 ≤ b := by
  have h := positive_cost hp hn hγ hd
  rw [qubit_log ha,qubit_log hb] at h
  constructor
  · by_contra! hc
    simp [show a = 0 by omega] at h
  · by_contra! hc
    simp [show b = 0 by omega] at h

lemma long_product (hp : ProductBound) (hn : 4 ≤ n)
    (ha : Fintype.card I = 2^a) (hb : Fintype.card J = 2^b)
    (hγ : 0 < γ) (hd : Decides same ρ σ T γ) :
    γ^2*(n:ℝ) ≤ 4*(a:ℝ)*b := by
  obtain ⟨p,hc,hm,hi⟩ := coupling hp hd (uniform n) hγ
  have hm' : p.E mismatch ≤ 1/2 :=
    le_of_mul_le_mul_left (by linarith only [hm]) (by positivity : 0 < 2*γ)
  have he := (diagonal_info hn (uniform_le n) hc hm').trans
    (mul_le_mul_of_nonneg_left hi (by norm_num))
  rw [qubit_log ha,qubit_log hb,← mul_div_assoc,le_div_iff₀ (by positivity)] at he
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_of_mul_le_mul_right _ h₂
  linarith only [he,mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (a:ℝ)*b*log 2)]

theorem product_lower (hp : ProductBound) (hn : 1 ≤ n)
    (ha : Fintype.card I = 2^a) (hb : Fintype.card J = 2^b)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/2) (hd : Decides same ρ σ T γ) :
    γ^2*(n:ℝ) ≤ 4*(a:ℝ)*b := by
  rcases le_or_gt 4 n with h|h
  · exact long_product hp h ha hb hγ hd
  obtain ⟨ia,ib⟩ := positive_length hp hn ha hb hγ hd
  have hl : (1:ℝ) ≤ (a:ℝ)*b := one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr ia) (Nat.one_le_cast.mpr ib)
  have hh : γ^2*(n:ℝ) ≤ 1^2*4 := by
    exact mul_le_mul (pow_le_pow_left₀ hγ.le (by linarith only [hγ']) _)
      (by exact_mod_cast h.le) (by positivity) (by positivity)
  linarith only [hl,hh]

theorem total_lower (hp : ProductBound) (hn : 1 ≤ n)
    (ha : Fintype.card I = 2^a) (hb : Fintype.card J = 2^b)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/2) (hd : Decides same ρ σ T γ) :
    γ*√(n:ℝ) ≤ (a:ℝ)+b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  nlinarith only [product_lower hp hn ha hb hγ hγ' hd,sq_nonneg ((a:ℝ)-b)]

theorem equality (hp : ProductBound) : Equality := by
  refine ⟨1/4,by norm_num,?_⟩
  intro n a b I J _ _ _ _ hn ha hb ρ σ T γ hγ hγ' hd
  have hs : (fun x y : Fin n → Bool => decide (x = y)) = same := by
    funext x y
    by_cases he : x = y <;> simp [same,he]
  rw [hs] at hd
  refine ⟨?_,positive_length hp hn ha hb hγ hd⟩
  have h : γ*n-1 ≤ (n:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hγ' (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]
  have hx := product_lower hp hn ha hb hγ hγ' hd
  linarith only [hx,mul_le_mul_of_nonneg_left h (sq_nonneg γ),
    Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]

end LogRank.PPT.EqComm
