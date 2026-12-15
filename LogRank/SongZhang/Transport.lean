module
public import LogRank.SongZhang.Interpolation

/-! Finite transport for local interpolation by completing the square in a second Gaussian factor. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι U : Type} [Fintype X] [Fintype ι] [Fintype U] [DecidableEq X] [DecidableEq ι]

def tens (A : Mat X) (V : X → U → ℝ) : Matrix X (X × U) ℝ :=
  Matrix.of fun y j => A y j.1 * V y j.2

def lift (X : Type) [DecidableEq X] (v : U → ℝ) : Matrix (X × U) X ℝ :=
  Matrix.of fun j x => if j.1 = x then v j.2 else 0

omit [DecidableEq X] in
lemma tens_gram (A : Mat X) (V : X → U → ℝ) (i j : X) :
    (tens A V * (tens A V)ᵀ) i j = (A * Aᵀ) i j * (V i ⬝ᵥ V j) := by
  simp only [tens,Matrix.mul_apply,Fintype.sum_prod_type,transpose_apply,Matrix.of_apply,
    dotProduct,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma lift_small {v : U → ℝ} (hv : v ⬝ᵥ v = 1) : Small (lift X v) := by
  intro z
  have h (i : X) (j : U) : (lift X v *ᵥ z) (i,j) = v j * z i := by
    change (∑ x, (if i = x then v j else 0) * z x) = _
    simp
  rw [dotProduct,Fintype.sum_prod_type,dotProduct]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  calc
    _ = (v ⬝ᵥ v) * (z i * z i) := by
      rw [dotProduct,Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by rw [h]; ring
    _ = _ := by rw [hv,one_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma tens_lift (A : Mat X) (B : Matrix X ι ℝ) (V : X → U → ℝ)
    (u : U → ℝ) (i : X) (j : ι) :
    (tens A V * lift X u * B) i j = (V i ⬝ᵥ u) * (A * B) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply (M := A),Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Matrix.mul_apply,tens,lift,Fintype.sum_prod_type,Matrix.of_apply,mul_ite,
    mul_zero]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp only [ite_true,dotProduct,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  exact fun y _ hy => sum_eq_zero fun _ _ => ite_eq_right hy

omit [Fintype X] [DecidableEq X] [DecidableEq ι] in
lemma complete_square (u v : ι → ℝ) {a b : ℝ} (hab : b < a) :
    (-(b/2))*((u+v) ⬝ᵥ (u+v)) +
      (-((a-b)/2))*((u - (b/(a-b)) • v) ⬝ᵥ (u - (b/(a-b)) • v)) =
    (-(a/2))*(u ⬝ᵥ u) + (-(a*b/(a-b)/2))*(v ⬝ᵥ v) := by
  rw [dot_sub_sq,dot_scale,dotProduct_smul,smul_eq_mul,
    add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u]
  have h := sub_pos.mpr hab
  field_simp
  ring

namespace Points
variable (p : Points X ι) {a b : ℝ}

def aux (a b : ℝ) : X ⊕ X × X → ι → ℝ :=
  Sum.elim (fun x => (-b/(a-b)) • p.z x) (fun ih => p.z ih.2 - (a/(a-b)) • p.z ih.1)

omit [Fintype X] [DecidableEq X] in
lemma aux_same (a b : ℝ) (i h j : X) :
    gauss p.z b h j *
      gauss (p.aux a b) (a-b) (Sum.inr (i,h)) (Sum.inr (i,j)) =
      gauss p.z a h j := by
  simp only [gauss_apply,aux,Sum.elim_inr,sub_sub_sub_cancel_right,← exp_add]
  congr 1
  ring

omit [Fintype X] [DecidableEq X] in
lemma aux_cross (hab : b < a) (i x h : X) :
    gauss (p.aux a b) (a-b) (Sum.inr (i,h)) (Sum.inl x) *
      gauss p.z b h x =
      gauss p.z (a*b/(a-b)) i x * gauss p.z a h i := by
  have e : p.aux a b (Sum.inr (i,h)) - p.aux a b (Sum.inl x) =
      (p.z h - p.z i) - (b/(a-b)) • (p.z i - p.z x) := by
    have ht := sub_pos.mpr hab
    ext j
    simp only [aux,Sum.elim_inr,Sum.elim_inl,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  rw [mul_comm,mul_comm (gauss p.z _ i x)]
  simp only [gauss_apply,e,← exp_add]
  congr 1
  simpa only [sub_add_sub_cancel] using complete_square (p.z h - p.z i) (p.z i - p.z x) hab

def line (a b : ℝ) (i h : X) : X ⊕ X × X → ℝ :=
  features (p.aux a b) (a-b) (Sum.inr (i,h))

def vector (a b : ℝ) (x : X) : X ⊕ X × X → ℝ :=
  features (p.aux a b) (a-b) (Sum.inl x)

def B (a b : ℝ) (i : X) := tens (features p.z b) (p.line a b i)

def A (a b : ℝ) (i : X) := back (features p.z a) * p.B a b i

def V (a b : ℝ) (x : X) := lift X (p.vector a b x)

lemma A_small (hb : 2 ≤ b) (hab : b < a) (i : X) : Small (p.A a b i) := by
  have e : p.B a b i * (p.B a b i)ᵀ = features p.z a * (features p.z a)ᵀ := by
    ext h j
    rw [B,tens_gram,feat_gram _ (by linarith : 0 ≤ b),line,line,feat_dot _ (sub_nonneg.mpr hab.le),
      feat_gram _ (by linarith : 0 ≤ a)]
    exact p.aux_same a b i h j
  exact (factor (show Dom (p.B a b i * (p.B a b i)ᵀ)
    (features p.z a * (features p.z a)ᵀ) by rw [e]; exact Dom.refl _)).2

lemma V_small (hab : b < a) (x : X) : Small (p.V a b x) := by
  apply lift_small
  rw [vector,feat_dot _ (sub_nonneg.mpr hab.le),gauss_self]

lemma move (hb : 2 ≤ b) (hab : b < a) (i x : X) :
    gauss p.z (a*b/(a-b)) i x • p.J i a = p.A a b i * p.V a b x * p.J x b := by
  have e : p.B a b i * p.V a b x * p.J x b =
      gauss p.z (a*b/(a-b)) i x • p.L i a := by
    ext h j
    rw [B,V,tens_lift,interpolate _ _ hb,line,vector,feat_dot _ (sub_nonneg.mpr hab.le),
      Matrix.smul_apply,smul_eq_mul,L_apply,L_apply,← mul_assoc,aux_cross _ hab,mul_assoc]
  rw [A,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (p.B _ _ _),e,Matrix.mul_smul,J]

theorem transport {t : ℝ} (ht : 2 ≤ t) : Transport p.z p.J t := by
  refine ⟨fun i _ h => p.J_bound i (ht.trans h),?_,?_⟩
  · intro i a b hb h
    rcases h.eq_or_lt with rfl|hab
    · exact Dom.refl _
    have e := p.move (ht.trans hb) hab i i
    rw [gauss_self,one_smul] at e
    intro v
    rw [e,quad_gram,quad_gram,← mulVec_mulVec]
    exact ((p.A_small (ht.trans hb) hab i).comp (p.V_small hab i)) _
  · intro a b hb h
    exact ⟨_,_,p.A a b,p.V a b,p.A_small (ht.trans hb) h,p.V_small h,p.move (ht.trans hb) h⟩

end Points
end LogRank.SongZhang.Gram
