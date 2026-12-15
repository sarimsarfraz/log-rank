module

public import LogRank.ScaleTransfer.Complex

/-!
# Symmetric tensors given as sums of pure powers

The power decomposition permits repeated contractions, finite differences
and norm comparisons to be written without degree-changing casts.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]

def pair (x : H → ℂ) (y : G → ℂ) : H × G → ℂ := fun a => x a.1 * y a.2

def pw (n : ℕ) (x : H → ℂ) : (Fin n → H) → ℂ := fun a => ∏ i, x (a i)

def mix (c : I → ℂ) (v : I → H → ℂ) : H → ℂ := ∑ i, c i • v i

def copies (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) := mix c (fun i => pw n (v i))

def partialPower (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ) (y : H → ℂ) :=
  copies v (fun i => c i * (v i ⬝ᵥ y)^j) n

lemma dot_pair (x u : H → ℂ) (y w : G → ℂ) :
    pair x y ⬝ᵥ pair u w = (x ⬝ᵥ u) * (y ⬝ᵥ w) := by
  simp only [dotProduct, pair, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype H] [Fintype G] in
lemma star_pair (x : H → ℂ) (y : G → ℂ) :
    star (pair x y) = pair (star x) (star y) := by
  funext a
  simp [pair]

lemma cnorm_pair (x : H → ℂ) (y : G → ℂ) :
    cnorm (pair x y) = cnorm x * cnorm y := by
  refine (sq_eq_sq₀ (cnorm_nn _) (mul_nonneg (cnorm_nn _) (cnorm_nn _))).mp ?_
  rw [cnorm_eq, star_pair,dot_pair,cnorm_mul,cnorm_mul,← Complex.ofReal_mul,
    Complex.ofReal_re,mul_pow]

lemma dot_pw (x u : H → ℂ) (n : ℕ) : pw n x ⬝ᵥ pw n u = (x ⬝ᵥ u)^n := by
  change (∑ a : Fin n → H, (∏ i, x (a i)) * ∏ i, u (a i)) = _
  simp only [← prod_mul_distrib, ← Fintype.prod_sum (fun _ : Fin n => fun i : H => x i * u i),
    prod_const,card_univ,Fintype.card_fin]
  rfl

omit [Fintype H] in
lemma star_pw (n : ℕ) (x : H → ℂ) : star (pw n x) = pw n (star x) := by
  funext a
  simp only [pw,Pi.star_apply,Complex.star_def,map_prod]

lemma cnorm_pw (x : H → ℂ) (n : ℕ) : cnorm (pw n x) = cnorm x ^ n := by
  refine (sq_eq_sq₀ (cnorm_nn _) (pow_nonneg (cnorm_nn _) _)).mp ?_
  rw [cnorm_eq,star_pw,dot_pw,cnorm_mul,← Complex.ofReal_pow,Complex.ofReal_re,pow_right_comm]

lemma mix_dot (c : I → ℂ) (v : I → H → ℂ) (y : H → ℂ) :
    mix c v ⬝ᵥ y = ∑ i, c i * (v i ⬝ᵥ y) := by
  simp only [mix,sum_dotProduct,smul_dotProduct,smul_eq_mul]

lemma dot_mix (x : H → ℂ) (c : I → ℂ) (v : I → H → ℂ) :
    x ⬝ᵥ mix c v = ∑ i, c i * (x ⬝ᵥ v i) := by
  simp only [mix,dotProduct_sum,dotProduct_smul,smul_eq_mul]

omit [Fintype H] in
lemma star_mix (c : I → ℂ) (v : I → H → ℂ) :
    star (mix c v) = mix (star c) (fun i => star (v i)) := by
  simp only [mix,star_sum,star_smul,Pi.star_apply]

omit [Fintype H] in
lemma smul_mix (r : ℂ) (c : I → ℂ) (v : I → H → ℂ) :
    r • mix c v = mix (fun i => r*c i) v := by
  simp only [mix,Finset.smul_sum,smul_smul]

lemma mix_gram (c : I → ℂ) (v : I → H → ℂ) :
    cnorm (mix c v)^2 =
      (∑ i, c i * (∑ j, star (c j) * (v i ⬝ᵥ star (v j)))).re := by
  rw [cnorm_eq,star_mix,mix_dot]
  simp only [dot_mix,Pi.star_apply]

lemma norm_mix_eq {c : I → ℂ} {v : I → H → ℂ} {u : I → G → ℂ}
    (h : ∀ i j, v i ⬝ᵥ star (v j) = u i ⬝ᵥ star (u j)) :
    cnorm (mix c v) = cnorm (mix c u) := by
  apply (sq_eq_sq₀ (cnorm_nn _) (cnorm_nn _)).mp
  simp only [mix_gram,h]

lemma copies_gram (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) :
    cnorm (copies v c n)^2 =
      (∑ i, c i * (∑ j, star (c j) * (v i ⬝ᵥ star (v j))^n)).re := by
  simp only [copies,mix_gram,star_pw,dot_pw]

lemma copies_split (v : I → H → ℂ) (c : I → ℂ) (m n : ℕ) :
    cnorm (copies v c (m+n)) =
      cnorm (mix c fun i => pair (pw m (v i)) (pw n (v i))) := by
  apply norm_mix_eq
  intro i j
  rw [star_pair,dot_pair,star_pw,star_pw,star_pw,dot_pw,dot_pw,dot_pw,pow_add]

lemma copies_succ (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) :
    cnorm (copies v c (n+1)) =
      cnorm (mix c fun i => pair (v i) (pw n (v i))) := by
  apply norm_mix_eq
  intro i j
  rw [star_pair,dot_pair,star_pw,star_pw,dot_pw,dot_pw,pow_succ']

lemma partial_step (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ) (y : H → ℂ) :
    cnorm (partialPower v c n (j+1) y) ≤ cnorm (partialPower v c (n+1) j y) * cnorm y := by
  refine cnorm_dual_bound fun u hu => ?_
  let z := mix (fun i => c i * (v i ⬝ᵥ y)^j) (fun i => pair (v i) (pw n (v i)))
  have he : partialPower v c n (j+1) y ⬝ᵥ u = z ⬝ᵥ pair y u := by
    simp only [z,partialPower,copies,mix_dot,dot_pair,pow_succ,mul_assoc]
  rw [he,partialPower,copies_succ]
  refine (cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (cnorm_nn _))
  rw [cnorm_pair]
  exact mul_le_of_le_one_right (cnorm_nn _) hu

lemma partial_zero (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :
    partialPower v c n 0 y = copies v c n := by simp [partialPower]

lemma partial_full (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :
    cnorm (partialPower v c 0 n y) = ‖copies v c n ⬝ᵥ pw n y‖ := by
  rw [copies,mix_dot]
  simp only [partialPower,copies,dot_pw,cnorm,mix,Finset.sum_apply,Pi.smul_apply,
    pw,smul_eq_mul,Fintype.sum_unique,Finset.prod_empty,univ_eq_empty,mul_one,
    Real.sqrt_sq (norm_nonneg _)]

lemma continuous_partial (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ) :
    Continuous (partialPower v c n j) := by
  unfold partialPower copies mix
  fun_prop

end LogRank.ScaleTransfer.Coord
