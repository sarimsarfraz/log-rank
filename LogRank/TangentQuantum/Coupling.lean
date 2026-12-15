module
public import LogRank.TangentQuantum.CrossEntropy

/-! A spectral coupling induced by multiplication by the mark. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


/-- The mark and program pair can be recovered by a fixed linear map. -/
def Lift (t : Signal μ V) (s : Signal μ S) (u : Signal μ U)
    (J : Matrix (U × S) V ℝ) : Prop :=
  ∀ x, 0 < μ x → J *ᵥ t.v x = prodVec (u.v x) (s.v x)

def rowBlock (J : Matrix (U × S) V ℝ) (a : U) : Matrix S V ℝ :=
  Matrix.of fun i j => J (a,i) j

omit [Fintype U] [Fintype S] in
lemma rowBlock_apply (J : Matrix (U × S) V ℝ) (a : U) (v : V → ℝ) (i : S) :
    (rowBlock J a *ᵥ v) i = (J *ᵥ v) (a,i) := rfl

lemma rowBlock_norm {J : Matrix (U × S) V ℝ} {b : ℝ} (hj : Op J b) (a : U) :
    Op (rowBlock J a) b := by
  have he : rowBlock J a = (push (Prod.mk a))ᵀ * J := by
    ext i j
    exact (push_tr_apply (Prod.mk a) (J.col j) i).symm
  rw [he]
  exact (Op.push (f := Prod.mk a) (fun _ _ h => (Prod.mk.inj h).2)).transpose.on_left hj

variable [DecidableEq V] [DecidableEq S]
  (t : Signal μ V) (s : Signal μ S) (u : Signal μ U)

def edge (i : V) (j : S) (a : U) : ℝ :=
  coef t (fun x => u.v x a * coord s j x) i

def coupling (i : V) (j : S) : ℝ := ∑ a, edge t s u i j a ^ 2

lemma coupling_nn (i : V) (j : S) : 0 ≤ coupling t s u i j :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma coupling_zero (i : V) (hi : mass t i = 0) (j : S) :
    coupling t s u i j = 0 := by
  simp only [coupling,edge,coef_zero _ _ hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow,sum_const_zero]

lemma edge_ratio (i : V) (j : S) (a : U) :
    edge t s u i j a ^ 2 / mass s j =
      coef s (fun x => wave t i x * u.v x a) j ^ 2 := by
  have he : coef s (fun x => wave t i x * u.v x a) j =
      (√(mass s j))⁻¹ * edge t s u i j a := by
    rw [coef, edge, coef, ← Law.E_mul_left]
    exact μ.E_congr fun x _ => by rw [wave]; ring
  rw [he, mul_pow,inv_pow,Real.sq_sqrt (mass_nn _ _),div_eq_mul_inv,mul_comm]

lemma coupling_rows (i : V) : ∑ j, coupling t s u i j / mass s j ≤ 1 := by
  simp only [coupling, Finset.sum_div, edge_ratio]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun a _ => bessel s (fun x => wave t i x * u.v x a)) ?_
  rw [← E_finset]
  refine le_trans ?_ (wave_energy t i)
  refine le_of_eq (μ.E_congr fun x hx => ?_)
  simp only [mul_pow, ← Finset.mul_sum, ← dot_sq, u.unit x hx, mul_one]

variable {t s u} {J : Matrix (U × S) V ℝ}
omit [DecidableEq V] [DecidableEq S] in
lemma Lift.eval (h : Lift t s u J) (a : U) (v : S → ℝ) (x : X) (hx : 0 < μ x) :
    u.v x a * (s.v x ⬝ᵥ v) = t.v x ⬝ᵥ ((rowBlock J a)ᵀ *ᵥ v) := by
  rw [mv_dot,transpose_transpose]
  simp only [dotProduct, Finset.mul_sum, rowBlock_apply, h x hx, prodVec,mul_assoc]

lemma Lift.edge (h : Lift t s u J) (i : V) (j : S) (a : U) :
    TangentQuantum.edge t s u i j a =
      √(mass t i) * ((rowBlock J a *ᵥ axis t i) ⬝ᵥ axis s j) := by
  rw [TangentQuantum.edge, show (fun x => u.v x a * coord s j x) =
    (fun x => u.v x a * (s.v x ⬝ᵥ axis s j)) from rfl]
  rw [coef_congr t (h.eval a (axis s j)),coef_dot,mv_dot _ (axis t i),transpose_transpose]

lemma Lift.columns (h : Lift t s u J) (j : S) : ∑ i, coupling t s u i j = mass s j := by
  have he (a : U) :
      ∑ i, TangentQuantum.edge t s u i j a ^ 2 =
        μ.E (fun x => (u.v x a * coord s j x) ^ 2) := by
    unfold TangentQuantum.edge coord
    rw [coef_congr t (h.eval a (axis s j)),coef_isometry]
    exact μ.E_congr fun x hx => by rw [h.eval _ _ x hx]
  unfold coupling
  rw [sum_comm]
  simp only [he,← E_finset]
  rw [← coord_sq]
  exact μ.E_congr fun x hx => by
    simp only [mul_pow,← Finset.sum_mul, ← dot_sq, u.unit x hx, one_mul]

lemma Lift.row_mass (h : Lift t s u J) (i : V) :
    ∑ j, coupling t s u i j = mass t i * ((J *ᵥ axis t i) ⬝ᵥ (J *ᵥ axis t i)) := by
  simp only [coupling,h.edge,mul_pow,Real.sq_sqrt (mass_nn t i)]
  rw [sum_comm]
  simp only [← Finset.mul_sum,axis_parseval]
  simp only [dotProduct,Fintype.sum_prod_type,rowBlock_apply]

lemma Lift.total (h : Lift t s u J) : ∑ i, ∑ j, coupling t s u i j = 1 := by
  rw [sum_comm]
  simp only [h.columns,mass_sum]

lemma Lift.charge (h : Lift t s u J) {b : ℝ} (hb : Op J b) (j : S) :
    ∑ i, coupling t s u i j / mass t i ≤ Fintype.card U * b^2 := by
  have he (i : V) (a : U) : TangentQuantum.edge t s u i j a ^ 2 / mass t i ≤
      ((rowBlock J a)ᵀ *ᵥ axis s j ⬝ᵥ axis t i)^2 := by
    rw [h.edge,mul_pow,Real.sq_sqrt (mass_nn t i), dotProduct_comm _ (axis s j),
      mv_dot (rowBlock J a)]
    rcases (mass_nn t i).eq_or_lt with hz|hp
    · simp only [← hz,zero_mul,zero_div]
      exact sq_nonneg _
    · rw [mul_div_cancel_left₀ _ hp.ne']
  simp only [coupling,Finset.sum_div]
  rw [sum_comm]
  refine le_trans (b := ∑ _a : U, b^2) (sum_le_sum fun a _ => ?_) ?_
  · refine (sum_le_sum fun i _ => he i a).trans ?_
    rw [axis_parseval]
    simpa only [axis_unit,mul_one] using (rowBlock_norm hb a).transpose.quad (axis s j)
  · simp only [sum_const,card_univ,nsmul_eq_mul,le_refl]

end LogRank.TangentQuantum
