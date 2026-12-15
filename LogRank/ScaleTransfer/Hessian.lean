module

public import LogRank.ScaleTransfer.Ball
public import LogRank.ScaleTransfer.PairBound

/-!
# Dimension-free Hilbert norm control of the second derivative

The pair contraction estimate can be tested directly on the difference
of the normalized Hessian and the tensor square of the slope.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J]
  {v : I → H → ℂ} {c : I → ℂ} {n : ℕ} {y o x h d : H → ℂ} {r M b : ℝ}

omit [Fintype H] in
lemma pair_smul (a b : ℂ) (x y : H → ℂ) :
    pair (a • x) (b • y) = (a*b) • pair x y := by
  funext i
  simp only [pair,Pi.smul_apply,smul_eq_mul]
  ring

lemma diagonal_scale {T : H × H → ℂ} (a : ℝ) (h : H → ℂ) :
    ‖pair ((a:ℂ) • h) ((a:ℂ) • h) ⬝ᵥ T‖ = a^2 * ‖pair h h ⬝ᵥ T‖ := by
  rw [pair_smul,smul_dotProduct,smul_eq_mul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,← sq,sq_abs]

lemma polarization_eq {T : H × H → ℂ}
    (hs : ∀ u w, pair u w ⬝ᵥ T = pair w u ⬝ᵥ T) (x y : H → ℂ) :
    4 * ‖pair x y ⬝ᵥ T‖ ≤ ‖pair (x+y) (x+y) ⬝ᵥ T‖ + ‖pair (x-y) (x-y) ⬝ᵥ T‖ := by
  have he : pair (x+y) (x+y) - pair (x-y) (x-y) =
      (2:ℂ) • pair x y + (2:ℂ) • pair y x := by
    funext i
    simp only [pair,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  have ha : pair (x+y) (x+y) ⬝ᵥ T - pair (x-y) (x-y) ⬝ᵥ T = 4 * (pair x y ⬝ᵥ T) := by
    rw [← sub_dotProduct,he,add_dotProduct,smul_dotProduct,smul_dotProduct,
      hs y x,smul_eq_mul]
    ring
  refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
  rw [ha,norm_mul]
  norm_num

lemma polarization {T : H × H → ℂ}
    (hs : ∀ u w, pair u w ⬝ᵥ T = pair w u ⬝ᵥ T)
    (hd : ∀ u, ‖pair u u ⬝ᵥ T‖ ≤ b * cnorm u^2) : BilBound T b := by
  intro x y
  rcases (cnorm_nn x).eq_or_lt with hx|hx
  · have he := cnorm_eq_zero.mp hx.symm
    simp [he,pair,cnorm_zero,dotProduct]
  rcases (cnorm_nn y).eq_or_lt with hy|hy
  · have he := cnorm_eq_zero.mp hy.symm
    simp [he,pair,cnorm_zero,dotProduct]
  let u := (cnorm y:ℂ) • x
  let w := (cnorm x:ℂ) • y
  have he := (polarization_eq hs u w).trans (add_le_add (hd _) (hd _))
  rw [cnorm_add_sq,cnorm_sub_sq] at he
  unfold u w at he
  rw [pair_smul, smul_dotProduct,smul_eq_mul,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,cnorm_real_smul,cnorm_real_smul,
    abs_of_pos hx,abs_of_pos hy] at he
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  linarith only [he]

lemma Peak.tangent_bound (p : Peak v c n y o r)
    (hx : cnorm (slope v c n y) ≤ 1) (h : H → ℂ)
    (ht : slope v c n y ⬝ᵥ h = 0) :
    ‖pair h h ⬝ᵥ bend v c n y‖ ≤ (2/r)/(n+1 : ℝ) * cnorm h ^ 2 := by
  rcases (cnorm_nn h).eq_or_lt with hh|hh
  · have he := cnorm_eq_zero.mp hh.symm
    simp [he,pair,cnorm_zero,dotProduct]
  have hs := p.quadratic hx (h := (((cnorm h)⁻¹:ℝ):ℂ) • h)
    (by rw [dotProduct_smul,ht,smul_zero])
    (by rw [cnorm_real_smul,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne'])
  rw [diagonal_scale] at hs
  field_simp at hs ⊢
  exact hs

def discrepancy (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :=
  bend v c n y - pair (slope v c n y) (slope v c n y)

lemma Peak.op (p : Peak v c n y o r) (hx : cnorm (slope v c n y) ≤ 1)
    (hy : cnorm y ≤ M) :
    BilBound (discrepancy v c n y) ((2/r)/(n+1:ℝ)*(1+M)^2) := by
  have hr := p.radius
  apply polarization _
  · intro h
    let x := slope v c n y
    let u := h - (x ⬝ᵥ h) • y
    have he : x ⬝ᵥ y = 1 := (slope_y v c n y).trans p.unit
    have hu : x ⬝ᵥ u = 0 := by
      unfold u
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,he,mul_one,sub_self]
    have hh : cnorm u ≤ (1+M)*cnorm h := by
      refine (cnorm_sub _ _).trans ?_
      rw [cnorm_smul]
      have ht := (cs x h).trans (mul_le_of_le_one_left (cnorm_nn _) hx)
      linarith only [mul_le_mul ht hy (cnorm_nn _) (cnorm_nn _)]
    have he' : pair h h ⬝ᵥ discrepancy v c n y = pair u u ⬝ᵥ bend v c n y := by
      have ht : pair u u = pair h h - (x ⬝ᵥ h) • pair y h -
          (x ⬝ᵥ h) • pair u y := by
        funext i
        simp only [pair,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        ring
      rw [discrepancy,dotProduct_sub,dot_pair,ht,sub_dotProduct,sub_dotProduct,
        smul_dotProduct,smul_dotProduct,bend_symm v c n y u y,bend_y,bend_y,
        dotProduct_comm h]
      change _ = _ - _ • (x ⬝ᵥ u)
      rw [hu,smul_zero,sub_zero,smul_eq_mul]
    rw [he',mul_assoc, ← mul_pow]
    exact (p.tangent_bound hx u hu).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cnorm_nn _) hh _) (by positivity))
  intro u w
  rw [discrepancy,dotProduct_sub,dotProduct_sub,dot_pair,dot_pair,bend_symm v c n y u w,
    mul_comm]



lemma pair_absorb {z e h u : ℝ} (hb : 0 ≤ b) (hu : 0 < u)
    (h₁ : z^2 ≤ h + b) (h₂ : h^2 ≤ z^2 / u + b^2)
    (he : 0 ≤ e) (h₃ : b ≤ e^2/4) (h₄ : 1/u ≤ e^2/4) : z ≤ e := by
  have hh : h ≤ z^2/4 + 1/u + b := by
    apply le_of_sq_le_sq _ (by positivity)
    refine h₂.trans ?_
    rw [div_eq_mul_one_div]
    nlinarith only [sq_nonneg (z^2/4 - 1/u),
      mul_nonneg (by positivity : 0 ≤ z^2/4 + 1/u) hb]
  exact le_of_sq_le_sq (by linarith only [h₁,hh,h₃,h₄]) he

/-- Contraction bound tested on the discrepancy itself. -/
lemma pair_control {u : J → H → ℂ} {d : J → ℂ} {e : ℝ}
    (hv : cnorm (copies v c (n+2)) ≤ 1) (hu : cnorm (copies u d n) ≤ 1)
    (hx : cnorm x ≤ 1)
    (hB : BilBound (pairPart v c n (copies u d n) - pair x x) b)
    (hb : 0 ≤ b) (he : 0 ≤ e) (h₁ : b ≤ e^2/4) (h₂ : 1/(n+1:ℝ) ≤ e^2/4) :
    cnorm (pairPart v c n (copies u d n) - pair x x) ≤ e := by
  let B := pairPart v c n (copies u d n)
  let T := B - pair x x
  have ht : BilBound (star T) b := hB.conjugate
  have ha : ‖pair x x ⬝ᵥ star T‖ ≤ b :=
    (ht x x).trans ((mul_le_of_le_one_right (mul_nonneg hb (cnorm_nn _)) hx).trans
      (mul_le_of_le_one_right hb hx))
  have hp := pair_bound ht hb hv hu
  rw [cnorm_star] at hp
  have hh : cnorm T^2 ≤ ‖B ⬝ᵥ star T‖ + b := by
    rw [cnorm_eq]
    have hs : T ⬝ᵥ star T = B ⬝ᵥ star T - pair x x ⬝ᵥ star T :=
      sub_dotProduct _ _ _
    rw [hs]
    exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add le_rfl ha))
  exact pair_absorb hb (by positivity) hh hp he h₁ h₂

end LogRank.ScaleTransfer.Coord
