module

public import LogRank.ScaleTransfer.RealParts

/-!
# Greedy approximation by an empirical average

The support inequality is enough to build the approximation directly.
The proof chooses an atom against the residual and estimates the
squared distance after one more observation.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type} [Fintype H] {R ε : ℝ} {n : ℕ}

lemma vnorm_add (x y : H → ℝ) : vnorm (x+y) ≤ vnorm x + vnorm y := by
  rw [← cnorm_lift,lift_add]
  simpa only [cnorm_lift] using cnorm_add (lift x) (lift y)

lemma vnorm_sub (x y : H → ℝ) : vnorm (x-y) ≤ vnorm x + vnorm y := by
  rw [← cnorm_lift,lift_sub]
  simpa only [cnorm_lift] using cnorm_sub (lift x) (lift y)

lemma vnorm_zero : vnorm (0 : H → ℝ) = 0 := by simp [vnorm]

lemma vnorm_eq_zero {x : H → ℝ} : vnorm x = 0 ↔ x = 0 := by
  rw [← dot_eq_zero,← vnorm_sq,sq_eq_zero_iff]

lemma vnorm_add_sq (x y : H → ℝ) :
    vnorm (x+y)^2 = vnorm x^2 + vnorm y^2 + 2*(x ⬝ᵥ y) := by
  rw [vnorm_sq,vnorm_sq,vnorm_sq,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm y x]
  ring

lemma vnorm_sub_sq (x y : H → ℝ) :
    vnorm (x-y)^2 = vnorm x^2 + vnorm y^2 - 2*(x ⬝ᵥ y) := by
  rw [vnorm_sq,vnorm_sq,vnorm_sq,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm y x]
  ring

def unitReal (v : H → ℝ) := (vnorm v)⁻¹ • v

lemma unitReal_pair (v : H → ℝ) : v ⬝ᵥ unitReal v = vnorm v := by
  rw [unitReal,dotProduct_smul,smul_eq_mul,← vnorm_sq,sq]
  by_cases h : vnorm v = 0
  · simp [h]
  exact inv_mul_cancel_left₀ h _

lemma unitReal_norm (v : H → ℝ) : vnorm (unitReal v) ≤ 1 := by
  rw [unitReal,vnorm_scale,abs_of_nonneg (inv_nonneg.mpr (vnorm_nn _))]
  by_cases h : vnorm v = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

lemma vnorm_sum_sq (v : Fin n → ℝ) :
    (∑ i, v i)^2 ≤ (n:ℝ) * ∑ i, (v i)^2 := by
  have hh := dot_cs (fun _ : Fin n => (1:ℝ)) v
  simpa only [dotProduct,sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    one_mul,mul_one] using hh

variable {S : Set (H → ℝ)} {v : H → ℝ}

def meanR (a : Fin n → H → ℝ) := (n:ℝ)⁻¹ • ∑ i, a i

lemma greedy_step (hv : vnorm v ≤ R)
    (h : ∀ x, ∃ d ∈ S, vnorm d ≤ R ∧ x ⬝ᵥ v ≤ x ⬝ᵥ d) (n : ℕ) :
    ∃ a : Fin n → H → ℝ, (∀ i, a i ∈ S) ∧
      vnorm ((n:ℝ) • v - ∑ i, a i)^2 ≤ n*(4*R^2) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [vnorm_zero]⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih
    let u := (n:ℝ) • v - ∑ i, a i
    obtain ⟨d,hd,hb,hh⟩ := h u
    refine ⟨Fin.cons d a,?_,?_⟩
    · intro i
      exact Fin.cases hd (fun j => ha j) i
    have hsub := pow_le_pow_left₀ (vnorm_nn _) ((vnorm_sub v d).trans (add_le_add hv hb)) 2
    have hcross : u ⬝ᵥ (v-d) ≤ 0 := by rw [dotProduct_sub]; exact sub_nonpos.mpr hh
    have heq : ((n+1:ℕ):ℝ) • v - ∑ i, Fin.cons d a i = u + (v-d) := by
      rw [Fin.sum_univ_succ,Nat.cast_succ,add_smul,one_smul,Fin.cons_zero]
      simp only [Fin.cons_succ]
      unfold u
      abel
    rw [heq,vnorm_add_sq,Nat.cast_succ]
    change vnorm u ^ 2 ≤ _ at he
    linarith only [he,hsub,hcross]

theorem greedy_average (hv : vnorm v ≤ R)
    (h : ∀ x, ∃ d ∈ S, vnorm d ≤ R ∧ x ⬝ᵥ v ≤ x ⬝ᵥ d)
    (hn : 0 < (n:ℝ)) (he : 0 ≤ ε) (hfit : 4*R^2 ≤ ε^2*n) :
    ∃ a : Fin n → H → ℝ, (∀ i, a i ∈ S) ∧ vnorm (v-meanR a) ≤ ε := by
  obtain ⟨a,ha,hb⟩ := greedy_step hv h n
  refine ⟨a,ha,le_of_sq_le_sq ?_ he⟩
  have heq : v-meanR a = (n:ℝ)⁻¹ • ((n:ℝ) • v - ∑ i, a i) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hn.ne',one_smul]
    rfl
  rw [heq,vnorm_scale,abs_of_pos (inv_pos.mpr hn),mul_pow,inv_pow,
    inv_mul_le_iff₀ (by positivity)]
  exact hb.trans ((mul_le_mul_of_nonneg_left hfit hn.le).trans_eq (by ring))

end LogRank.ScaleTransfer.Coord
