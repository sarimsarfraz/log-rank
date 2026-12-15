module

public import LogRank.ScaleTransfer.Cap

/-!
# Producing the small error for division

The second price is a vector d orthogonal to the second signal. Its
ordinary norm is uniformly bounded. All other error terms carry a
perpendicular projection on the first input.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {p : H → ℝ} {q d : G → ℝ} {F c M R : ℝ} {Z : H × G → ℝ}

def slice (p : H → ℝ) (Z : H × G → ℝ) : G → ℝ :=
  fun j => ∑ i, p i * Z (i,j)

lemma slice_dot (p : H → ℝ) (y : G → ℝ) (Z : H × G → ℝ) :
    prodVec p y ⬝ᵥ Z = y ⬝ᵥ slice p Z := by
  simp only [prodVec,slice,dotProduct,Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma slice_dotC (p : H → ℝ) (y : G → ℂ) (Z : H × G → ℝ) :
    pair (lift p) y ⬝ᵥ lift Z = y ⬝ᵥ lift (slice p Z) := by
  simp only [pair,lift,slice,dotProduct,Fintype.sum_prod_type,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma slice_bound (hp : vnorm p = 1) (Z : H × G → ℝ) :
    vnorm (slice p Z) ≤ vnorm Z := by
  apply real_dual_bound (vnorm_nn _)
  intro v hv
  rw [← slice_dot]
  refine (dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) ?_)
  rwa [vnorm_prod,hp,one_mul]

def defect (p : H → ℝ) (Z : H × G → ℝ) (d : G → ℝ) (c : ℝ) : H × G → ℝ :=
  prodVec p d + c⁻¹ • (Z - prodVec p (slice p Z))

omit [Fintype G] in
lemma perp_pair (p : H → ℝ) (x : H → ℂ) (y : G → ℂ) :
    pair (perp p x) y = pair x y - (x ⬝ᵥ lift p) • pair (lift p) y := by
  funext a
  simp only [perp,pair,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma defect_value (ho : q ⬝ᵥ d = 0) (x : H → ℂ) (y : G → ℂ) :
    pair x y ⬝ᵥ lift (defect p Z d c) =
      (x ⬝ᵥ lift p) * (perp q y ⬝ᵥ lift d) + ((c⁻¹:ℝ):ℂ) * (pair (perp p x) y ⬝ᵥ lift Z) := by
  rw [defect,lift_add,lift_smul,lift_sub,lift_pair,lift_pair,dotProduct_add,
    dotProduct_smul,smul_eq_mul,dotProduct_sub,dot_pair,dot_pair,perp_pair,sub_dotProduct,
    smul_dotProduct,smul_eq_mul,slice_dotC,perp,sub_dotProduct,smul_dotProduct,dot_lift,
    ho,Complex.ofReal_zero,smul_zero,sub_zero]

lemma defect_graph {x : H → ℝ} {y : G → ℝ}
    (hy : y ⬝ᵥ d + y ⬝ᵥ q = c⁻¹ * (y ⬝ᵥ slice p Z)) :
    prodVec x y ⬝ᵥ defect p Z d c + prodVec x y ⬝ᵥ prodVec p q =
      c⁻¹ * (prodVec x y ⬝ᵥ Z) := by
  rw [defect,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_sub,
    prod_dot,prod_dot,prod_dot]
  linear_combination (x ⬝ᵥ p) * hy

lemma inv_score (hc : 1/3 ≤ c) : 0 < c ∧ |c⁻¹| ≤ 3 := by
  have hp : 0 < c := by linarith only [hc]
  exact ⟨hp,by rw [abs_of_pos (by positivity),inv_le_iff_one_le_mul₀ hp]; linarith⟩

lemma defect_norm (hp : vnorm p = 1) (hd : vnorm d ≤ 100) (hc : 1/3 ≤ c)
    (hZ : vnorm Z ≤ R) :
    cnorm (lift (defect p Z d c)) ≤ 100 + 6*R := by
  rw [defect,lift_add]
  refine (cnorm_add _ _).trans (add_le_add ?_ ?_)
  · rwa [cnorm_lift,vnorm_prod,hp,one_mul]
  rw [lift_smul,cnorm_real_smul,lift_sub]
  calc
    _ ≤ 3 * (vnorm Z + vnorm (prodVec p (slice p Z))) := by
      refine mul_le_mul (inv_score hc).2 ?_ (cnorm_nn _) (by norm_num)
      simpa only [cnorm_lift] using cnorm_sub (lift Z) (lift (prodVec p (slice p Z)))
    _ ≤ _ := by
      rw [vnorm_prod,hp,one_mul]
      linarith only [hZ,slice_bound hp Z]

lemma defect_size (hp : vnorm p = 1) (hd : vnorm d ≤ 100) (hc : 1/3 ≤ c)
    (hZ : vnorm Z ≤ R) (hr : 1 ≤ R) (hm : gap*R ≤ M) :
    cnorm ((boost:ℂ) • lift (defect p Z d c)) ≤ M^2 := by
  rw [cnorm_real_smul,abs_of_pos boost_pos]
  refine (mul_le_mul_of_nonneg_left (defect_norm hp hd hc hZ) boost_pos.le).trans ?_
  unfold boost
  unfold gap at hm
  linarith only [hr,hm,sq_nonneg (M-1)]

theorem defect_test (h : Cap N A Y F Z) (hf : 0 < F)
    (hp : vnorm p = 1) (ht : firstTests N A p (1/F))
    (hq : vnorm q = 1) (hd : vnorm d ≤ 100) (ho : q ⬝ᵥ d = 0) (hc : 1/3 ≤ c) :
    PairTest (localSet p F (firstAtoms N A F)) (localSet q gap (secondAtoms Y))
      ((boost:ℂ) • lift (defect p Z d c)) := by
  intro x y hx hy
  have hx' := cs x (lift p)
  rw [cnorm_lift,hp,mul_one] at hx'
  have hy' : ‖perp q y ⬝ᵥ lift d‖ ≤ (1/gap)*100 := by
    refine (cs _ _).trans (mul_le_mul (hy.perp_bound hq gap_pos) (by rwa [cnorm_lift])
      (cnorm_nn _) (by have := gap_pos; positivity))
  have hh := h.projected hf hp ht hx hy
  rw [dotProduct_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos boost_pos,defect_value ho]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) boost_pos.le) ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₁ := (mul_le_of_le_one_left (norm_nonneg _) (hx'.trans hx.base)).trans hy'
  have h₂ := mul_le_mul (inv_score hc).2 hh (norm_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) boost_pos.le).trans ?_
  norm_num [gap,boost]

end LogRank.ScaleTransfer.Coord
