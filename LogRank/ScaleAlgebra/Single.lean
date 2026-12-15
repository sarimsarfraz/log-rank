module

public import LogRank.ScaleAlgebra.Trial

/-!
# One-block lower bounds and rank-one tests
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]

lemma projector_norm (v : I → ℝ) : fnorm (projector v) = v ⬝ᵥ v := by
  rw [fnorm,hs2_trace,symm_of_psd (posSemidef_projector _),← quad_trace,
    quad_projector,sqrt_sq (dot_nn _)]

lemma cone_le_one [DecidableEq I] {X : Mat I} (hx : X ∈ coneBall I) : Dom X 1 := by
  intro v
  have h := (le_abs_self _).trans (ip_bound X (projector v))
  rw [ip,symm_of_psd hx.1,← quad_trace,projector_norm] at h
  rw [quad_one]
  exact h.trans (mul_le_of_le_one_left (dot_nn _) hx.2)

lemma energy_projector (X : Matrix I J ℝ) (v : I → ℝ) (w : J → ℝ) :
    energy X (projector v) (projector w) = (v ⬝ᵥ X *ᵥ w)^2 := by
  have ht := quad_compress Xᵀ (projector w) v
  rw [transpose_transpose] at ht
  rw [energy_flip,ip,symm_of_psd (posSemidef_projector _),trace_mul_comm,← quad_trace,
    act,ht,quad_projector,dotProduct_comm,← mv_dot]

lemma small_of_energy (X : Matrix I J ℝ) {r c : ℝ} (hc : r^2 * c ≤ 1)
    (h : ∀ P : Mat I, P.PosSemidef → ∀ Q : Mat J, Q.PosSemidef →
      energy X P Q ≤ c * fnorm P * fnorm Q) : Small (r • X) := by
  intro w
  let v := X *ᵥ w
  have ht := h (projector v) (posSemidef_projector _) (projector w) (posSemidef_projector _)
  rw [energy_projector,projector_norm,projector_norm] at ht
  rw [smul_mulVec,dot_scale]
  by_cases hv : v = 0
  · change r^2 * (v ⬝ᵥ v) ≤ _
    rw [hv,zero_dotProduct,mul_zero]
    exact dot_nn _
  have hp : 0 < v ⬝ᵥ v := (dot_nn v).lt_of_ne (Ne.symm (dot_eq_zero.not.mpr hv))
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = r^2 * (v ⬝ᵥ v)^2 := by change v ⬝ᵥ v * (r^2 * (v ⬝ᵥ v)) = _; ring
    _ ≤ r^2 * (c * (v ⬝ᵥ v) * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = r^2 * c * (v ⬝ᵥ v * (w ⬝ᵥ w)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hp.le (dot_nn _)) hc

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]
  {S : Finset A} {D : Family A W}

def unitFactor (n s : ℕ) : ℝ := √(portion n) * blockWeight n s ^ 2

lemma unitFactor_pos (n s : ℕ) : 0 < unitFactor n s :=
  mul_pos (sqrt_pos.mpr (portion_pos _)) (pow_pos (blockWeight_pos _ _) _)

lemma unitFactor_product (n s t : ℕ) :
    unitFactor n s * unitFactor n t =
      portion n * blockWeight n s ^ 2 * blockWeight n t ^ 2 := by
  unfold unitFactor
  rw [mul_mul_mul_comm,← sq,sq_sqrt (portion_pos _).le,mul_assoc]

lemma retain_one (n : ℕ) (d : Admissible D) (S : Finset A) :
    Dom ((Division.all S).combine (blockWeight n S.card ^ 2 • D S)
      (assemble n D Sᶜ)) (assemble n D univ) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [card_empty,blockWeight_zero,one_pow,one_smul]
    refine Dom.trans ?_ (retain_empty n d (Division.all ∅))
    apply dom_pull
    exact kron_dom (d.pd _).posSemidef (assemble_pd n d _).posSemidef PosSemidef.one
      (assemble_pd n d _).posSemidef (cone_le_one ⟨(d.pd _).posSemidef,d.bound _⟩) (Dom.refl _)
  exact retain_single n d (Division.all S) hs

lemma cut_lower {X : Mat (Words W S)} (n : ℕ) (d : Admissible D) (hx : X.PosSemidef)
    (h : Dom (√(portion n) • X) (D S)) :
    Dom ((unitFactor n S.card • X) ⊗ₖ assemble n D Sᶜ)
      (pull (cutWords W S).symm (whole n D)) := by
  apply pull_dom (cutWords W S)
  rw [pull_cancel',whole,← all_cut,← pull_comp]
  apply dom_pull
  refine Dom.trans ?_ (retain_one n d S)
  apply dom_pull
  refine kron_dom (hx.smul (unitFactor_pos _ _).le) (assemble_pd _ d _).posSemidef
    ((d.pd _).posSemidef.smul (sq_nonneg _)) (assemble_pd _ d _).posSemidef ?_ (Dom.refl _)
  simpa only [smul_smul,mul_comm _ (√_),unitFactor] using h.scale (sq_nonneg (blockWeight n S.card))

end LogRank.ScaleAlgebra
