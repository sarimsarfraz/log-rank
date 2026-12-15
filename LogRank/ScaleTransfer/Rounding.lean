module

public import LogRank.ScaleTransfer.Crossing

/-!
# Extraction from approximate symmetry

Averaging the defect over the first tensor coordinate gives a single
row of small relative defect. For a transposition of two copies of
one factor the resulting approximation is a pure tensor in that factor.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I : Type} [Fintype H] [Fintype G] [Fintype I]
  {v : I → H → ℂ} {c : I → ℂ} {x : H → ℂ} {ε δ : ℝ}

lemma cnorm_comp (f : G → ℂ) (e : H ≃ G) : cnorm (f ∘ e) = cnorm f := by
  rw [cnorm,cnorm]
  congr 1
  exact e.sum_comp (fun i => ‖f i‖ ^ 2)

lemma cnorm_sub_comm (x y : H → ℂ) : cnorm (x-y) = cnorm (y-x) := by
  rw [← cnorm_neg,neg_sub]

lemma cnorm_triangle (x y z : H → ℂ) :
    cnorm (x-z) ≤ cnorm (x-y) + cnorm (y-z) := by
  exact (sub_add_sub_cancel x y z) ▸ cnorm_add (x-y) (y-z)

lemma symmetry (e : H × H ≃ H × H)
    (hv : ∀ i a, pair (v i) (v i) (e a) = pair (v i) (v i) a)
    (h : cnorm (mix c (fun i => pair (v i) (v i)) - pair x x) ≤ ε) :
    cnorm (pair x x - pair x x ∘ e) ≤ 2 * ε := by
  let T := mix c (fun i => pair (v i) (v i))
  have he : T - pair x x ∘ e = (T - pair x x) ∘ e := by
    funext a
    simp only [T,mix,Function.comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,hv]
  refine (cnorm_triangle _ T _).trans ?_
  rw [he,cnorm_comp,cnorm_sub_comm _ T,two_mul]
  exact add_le_add h h

theorem good_row (e : H × H ≃ H × H)
    (hv : ∀ i a, pair (v i) (v i) (e a) = pair (v i) (v i) a)
    (h : cnorm (mix c (fun i => pair (v i) (v i)) - pair x x) ≤ ε)
    (hd : 2 * ε < cnorm x * δ) :
    ∃ a, x a ≠ 0 ∧ cnorm (x - ((x a)⁻¹ • row (pair x x ∘ e) a)) ≤ δ := by
  have hl := (symmetry e hv h).trans_lt hd
  have hl2 := pow_lt_pow_left₀ hl (cnorm_nn _) (by decide : 2 ≠ 0)
  rw [cnorm_rows,mul_pow,cnorm_sq,Finset.sum_mul] at hl2
  obtain ⟨a,_,ha⟩ := exists_lt_of_sum_lt hl2
  have hxa : x a ≠ 0 := by
    intro h0
    rw [h0,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at ha
    exact (sq_nonneg _).not_gt ha
  have hε := (cnorm_nn _).trans h
  have hδ := pos_of_mul_pos_right (show 0 < cnorm x * δ by linarith only [hd,hε]) (cnorm_nn _)
  have he : row (pair x x - pair x x ∘ e) a =
      x a • (x - (x a)⁻¹ • row (pair x x ∘ e) a) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hxa,one_smul]
    rfl
  rw [he,cnorm_smul,← mul_pow] at ha
  refine ⟨a,hxa,(mul_le_mul_iff_right₀ (norm_pos_iff.mpr hxa)).mp ?_⟩
  exact le_of_sq_le_sq ha.le (by positivity)

def exchange (H G : Type) : ((H × G) × (H × G)) ≃ ((H × G) × (H × G)) where
  toFun a := ((a.2.1,a.1.2),(a.1.1,a.2.2))
  invFun a := ((a.2.1,a.1.2),(a.1.1,a.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_approx {v : I → H → ℂ} {w : I → G → ℂ} {x : H × G → ℂ}
    (h : cnorm (mix c (fun i => pair (pair (v i) (w i)) (pair (v i) (w i))) -
      pair x x) ≤ ε) (hd : 2 * ε < cnorm x * δ) :
    ∃ u : H → ℂ, ∃ z : G → ℂ, cnorm (x - pair u z) ≤ δ := by
  obtain ⟨⟨a,b⟩,_,ha⟩ := good_row (exchange H G) (by
    intro i p
    simp only [pair,exchange,Equiv.coe_fn_mk]
    ring) h hd
  refine ⟨fun i => (x (a,b))⁻¹ * x (i,b),fun j => x (a,j),?_⟩
  simpa only [pair,row,exchange,Equiv.coe_fn_mk,Function.comp_def,
    ← mul_assoc,Pi.smul_def,smul_eq_mul] using! ha

end LogRank.ScaleTransfer.Coord
