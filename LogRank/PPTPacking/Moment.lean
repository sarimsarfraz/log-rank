module
public import LogRank.PPTPacking.Witness
public import LogRank.Fourier

/-!
# A real sign representation and the centered fourth moment of its column frame
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X Y : Type} [Fintype I] [Fintype Y] {γ κ : ℝ}
  {μ : Law Y} {u : X → I → ℝ} {v : Y → I → ℝ} {f : X → Y → Bool}

/-- The column vectors have identity second moment. -/
def Isotropic (μ : Law Y) (v : Y → I → ℝ) :=
  ∀ i j, μ.E (fun y => v y i * v y j) = if i = j then 1 else 0

def Represents (f : X → Y → Bool) (u : X → I → ℝ) (v : Y → I → ℝ) :=
  ∀ x y, ∑ i, u x i * v y i = LogRank.sign (f x y)

/-- The ordinary fourth moment acting on ordered pairs of coordinates. -/
def fourth (μ : Law Y) (v : Y → I → ℝ) : Mat (I × I) :=
  Matrix.of fun p q =>
    ↑(μ.E fun y => v y p.1 * v y p.2 * (v y q.1 * v y q.2))

omit [Fintype I] in
lemma fourth_herm (μ : Law Y) (v : Y → I → ℝ) : (fourth μ v).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply,fourth,Matrix.of_apply,Complex.star_def,Complex.conj_ofReal]
  exact congrArg Complex.ofReal (μ.E_congr fun _ _ => mul_comm _ _)

omit [Fintype I] in
lemma fourth_middle (μ : Law Y) (v : Y → I → ℝ) : Middle (fourth μ v) := by
  intro i j k l
  simp only [fourth,Matrix.of_apply]
  exact congrArg Complex.ofReal (μ.E_congr fun _ _ => by ring)

omit [Fintype I] in
lemma fourth_pt (μ : Law Y) (v : Y → I → ℝ) : pt (fourth μ v) = fourth μ v := by
  ext i j
  simp only [pt,fourth,Matrix.of_apply]
  exact congrArg Complex.ofReal (μ.E_congr fun _ _ => by ring)

lemma fourth_action (μ : Law Y) (v : Y → I → ℝ) (a : I → ℝ) (p : I × I) :
    (fourth μ v *ᵥ square a) p =
      ↑(μ.E fun y => v y p.1 * v y p.2 * (∑ i, a i * v y i)^2) := by
  simp only [Matrix.mulVec,dotProduct,fourth,Matrix.of_apply,square,Law.E,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,Complex.ofReal_inj,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_prod_type,sq,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma Isotropic.energy (hi : Isotropic μ v) (a : I → ℝ) :
    μ.E (fun y => (∑ i, a i * v y i)^2) = ∑ i, a i ^ 2 := by
  have he (y : Y) : (∑ i, a i * v y i)^2 =
      ∑ i, ∑ j, a i * a j * (v y i * v y j) := by
    rw [sq,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring
  have hsum (F : Y → I → ℝ) :
      μ.E (fun y => ∑ i, F y i) = ∑ i, μ.E (fun y => F y i) := by
    simp only [Law.E,Finset.mul_sum]
    exact sum_comm
  unfold Isotropic at hi
  simp only [he,hsum,Law.E_mul_left,hi,mul_ite,mul_one,mul_zero,sum_ite_eq,
    mem_univ,ite_true,sq]

lemma Represents.unit (h : Represents f u v) (hi : Isotropic μ v) (x : X) :
    UnitVec (u x) := by
  unfold Represents at h
  rw [UnitVec,← hi.energy]
  simp only [h,sign_sq,μ.E_const]

lemma Represents.fix (h : Represents f u v) (hi : Isotropic μ v) (x : X) :
    fourth μ v *ᵥ square (u x) = omega I := by
  ext p
  unfold Represents at h
  unfold Isotropic at hi
  rw [fourth_action]
  simp only [h,sign_sq,mul_one,hi,omega,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]

lemma Represents.interpolates (h : Represents f u v) (hi : Isotropic μ v)
    (hk : 1 ≤ κ) (hb : Op (centered (fourth μ v)) κ) :
    Interpolates u (1/(2*κ)) :=
  of_fourth (fourth_herm μ v) (fourth_pt μ v) (fourth_middle μ v) (h.unit hi)
    (h.fix hi) hk hb

end LogRank.PPT.Packing
