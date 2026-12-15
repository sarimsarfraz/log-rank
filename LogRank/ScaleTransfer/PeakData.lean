module

public import LogRank.ScaleTransfer.Hessian

/-!
# Normalizing at a first crossing

Two bounds on shorter partial contractions control the slope and the
pair tensor. Only a local ball estimate is used for the derivatives.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I : Type} [Fintype H] [Fintype I]
  {v : I → H → ℂ} {c : I → ℂ} {n j : ℕ} {y o : H → ℂ} {M ε : ℝ}

lemma scale_partial (v : I → H → ℂ) (c : I → ℂ) (a : ℂ)
    (n j : ℕ) (y : H → ℂ) :
    partialPower v (fun i => a * c i) n j y = a • partialPower v c n j y := by
  simp only [partialPower,copies,smul_mix,mul_assoc]

lemma normalized_partial (v : I → H → ℂ) (c : I → ℂ) {r : ℝ}
    (hr : 0 < r) (n j : ℕ) (y : H → ℂ) :
    cnorm (partialPower v (fun i => (r:ℂ)⁻¹ * c i) n j y) =
    (cnorm (partialPower v c n j y)) / r := by
  rw [scale_partial,cnorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,inv_mul_eq_div]

def evalCoeffs (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (θ : (Fin n → H) → ℂ) :=
  fun i => c i * (pw n (v i) ⬝ᵥ θ)

lemma eval_form (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ)
    (θ : (Fin n → H) → ℂ) (z : H → ℂ) :
    form v (evalCoeffs v c n θ) j z = partialPower v c n (j+2) z ⬝ᵥ θ := by
  simp only [form,evalCoeffs,partialPower,copies,mix_dot]
  exact sum_congr rfl fun _ _ => by ring

lemma eval_slope (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ)
    (θ : (Fin n → H) → ℂ) (z u : H → ℂ) :
    slope v (evalCoeffs v c n θ) j z ⬝ᵥ u =
      mix (fun i => c i * (v i ⬝ᵥ z)^(j+1)) (fun i => pair (v i) (pw n (v i))) ⬝ᵥ
      pair u θ := by
  simp only [slope,evalCoeffs,mix_dot,dot_pair]
  exact sum_congr rfl fun _ _ => by ring

lemma eval_bend (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ)
    (θ : (Fin n → H) → ℂ) (z : H → ℂ) :
    bend v (evalCoeffs v c n θ) j z =
      pairPart v (fun i => c i * (v i ⬝ᵥ z)^j) n θ := by
  apply congrArg (fun d => mix d (fun i => pair (v i) (v i)))
  funext i
  simp only [evalCoeffs]
  ring

lemma dual_copies (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) :
    ∃ d : I → ℂ, unitDual (copies v c n) = copies (fun i => star (v i)) d n := by
  refine ⟨fun i => (cnorm (copies v c n):ℂ)⁻¹ * star (c i),?_⟩
  simp only [unitDual,copies,star_mix,star_pw,smul_mix,Pi.star_apply]

lemma mul_unit_bound {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a*b ≤ 1 := (mul_le_of_le_one_left hb ha).trans hb'

theorem peak_data (hM : 2 ≤ M) (he : 0 ≤ ε)
    (hj : 64 * (1+M)^2 ≤ ε^2 * (j+1:ℝ))
    (hn : 4 ≤ ε^2 * (n+1:ℝ))
    (hy : cnorm y ≤ M) (hyo : cnorm (y-o) ≤ 1/8)
    (hm : cnorm (partialPower v c n (j+2) y) = 1)
    (hmax : ∀ z, cnorm (z-o) ≤ 1/8 → cnorm (partialPower v c n (j+2) z) ≤ 1)
    (hprev : cnorm (partialPower v c (n+1) (j+1) y) ≤ 1)
    (hprev' : cnorm (partialPower v c (n+2) j y) ≤ 1) :
    ∃ x : H → ℂ, cnorm x ≤ 1 ∧ x ⬝ᵥ y = 1 ∧
      y-o = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x ∧
      ∃ d : I → ℂ, cnorm (mix d (fun i => pair (v i) (v i)) - pair x x) ≤ ε := by
  let θ := unitDual (partialPower v c n (j+2) y)
  let e := evalCoeffs v c n θ
  have hθ : cnorm θ ≤ 1 := dual_le _
  have p : Peak v e j y o (1/8) := by
    refine ⟨by norm_num,hyo,?_,?_⟩
    · rw [show e = evalCoeffs v c n θ from rfl,eval_form]
      unfold θ
      rw [dual_pair,hm,Complex.ofReal_one]
    intro z hz
    unfold e
    rw [eval_form]
    exact (Complex.re_le_norm _).trans ((cs _ _).trans (mul_unit_bound
      (hmax z hz) (cnorm_nn _) hθ))
  let x := slope v e j y
  have hx : cnorm x ≤ 1 := by
    apply cnorm_dual_bound
    intro u hu
    unfold x e
    rw [eval_slope]
    rw [partialPower,copies_succ] at hprev
    refine (cs _ _).trans (mul_unit_bound hprev (cnorm_nn _) ?_)
    rw [cnorm_pair]
    exact mul_unit_bound hu (cnorm_nn _) hθ
  refine ⟨x,hx,(slope_y _ _ _ _).trans p.unit,p.radial,fun i => e i * (v i ⬝ᵥ y)^j,?_⟩
  have ho := p.op hx hy
  unfold discrepancy at ho
  change cnorm (bend v e j y - pair x x) ≤ ε
  obtain ⟨d,hd⟩ := dual_copies v (fun i => c i * (v i ⬝ᵥ y)^(j+2)) n
  have hb : bend v e j y = pairPart v (fun i => c i * (v i ⬝ᵥ y)^j) n
      (copies (fun i => star (v i)) d n) :=
    (eval_bend _ _ _ _ θ _).trans (congrArg _ hd)
  rw [hb] at ho ⊢
  have hh : cnorm (copies (fun i => star (v i)) d n) ≤ 1 := by rw [← hd]; exact hθ
  refine pair_control hprev' hh hx ho (by positivity) he ?_ ?_
  · field_simp
    linarith only [hj]
  field_simp
  linarith only [hn]

end LogRank.ScaleTransfer.Coord
