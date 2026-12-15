module
public import LogRank.SongZhang.Regression

/-! The matrix recursion for prediction at one anchor. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι T : Type} [Fintype ι] [Fintype T]

def form (a : T → ι → ℝ) (F : Mat ι) : Mat T :=
  Matrix.of a * F * (Matrix.of a)ᵀ

omit [Fintype T] in
lemma form_psd (a : T → ι → ℝ) {F : Mat ι} (h : F.PosSemidef) : (form a F).PosSemidef := by
  simpa only [form,transpose_transpose] using psd_compress h (Matrix.of a)ᵀ

lemma form_quad (a : T → ι → ℝ) (F : Mat ι) (c : T → ℝ) :
    quad (form a F) c = quad F (linear a c) := by
  have t := quad_compress (Matrix.of a)ᵀ F c
  rw [transpose_transpose,mulVec_transpose,vecMul_eq_sum] at t
  exact t

lemma Dom.form {F G : Mat ι} (h : Dom F G) (a : T → ι → ℝ) :
    Dom (Gram.form a F) (Gram.form a G) := by
  intro c
  rw [form_quad,form_quad]
  exact h _

lemma norm_linear (a : T → ι → ℝ) (c : T → ℝ) :
    quad (gram a) c = linear a c ⬝ᵥ linear a c := quad_gram_vec _ _

omit [Fintype T] in
lemma form_gram (a : T → ι → ℝ) (U : Mat ι) :
    form a (Uᵀ * U) = gram (fun t => U *ᵥ a t) := by
  rw [form,← Matrix.mul_assoc,Matrix.mul_assoc _ U]
  have e : Matrix.of a * Uᵀ = (U * (Matrix.of a)ᵀ)ᵀ := by
    rw [transpose_mul,transpose_transpose]
  rw [e]
  ext i j
  rw [gram_dot,gram_apply,col_mul,col_mul]
  rfl

variable [DecidableEq ι]

structure Model (T ι : Type) [Fintype ι] [DecidableEq ι] where
  a : T → ι → ℝ
  W : Mat ι
  R : Mat ι
  k : ℝ
  M : ℝ
  hk : 1 ≤ k
  hM : 1 ≤ M
  hw : W.PosDef
  hr : R.PosDef
  wmin : Dom 1 W
  rmin : Dom 1 R

namespace Model
variable (m : Model T ι)

omit [Fintype T] in
lemma kpos : 0 < m.k := lt_of_lt_of_le zero_lt_one m.hk

omit [Fintype T] in
lemma Mpos : 0 < m.M := lt_of_lt_of_le zero_lt_one m.hM

def toll (F : Mat ι) : Mat T :=
  m.k • pwr (form m.a F) 2 + (m.k^2) • pwr (form m.a F) 3

def objective (F : Mat ι) (z : ι → ℝ) (c : T → ℝ) : ℝ :=
  quad m.W z + (quad (m.toll F) c + m.M * quad m.R (z - linear m.a c))

lemma objective_eq (F : Mat ι) (z : ι → ℝ) (c : T → ℝ) :
    m.objective F z c =
      quad m.W z +
        (m.k * quad (pwr (form m.a F) 2) c + m.k^2 * quad (pwr (form m.a F) 3) c) +
        m.M * quad m.R (z - linear m.a c) := by
  rw [objective,toll,quad_plus,quad_smul,quad_smul,← add_assoc]

lemma toll_psd {F : Mat ι} (h : F.PosSemidef) : (m.toll F).PosSemidef :=
  ((pwr_psd (form_psd _ h) _).smul m.kpos.le).add
    ((pwr_psd (form_psd _ h) _).smul (sq_nonneg _))

lemma objective_mono {F G : Mat ι} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (h : Dom F G) (z : ι → ℝ) (c : T → ℝ) :
    m.objective F z c ≤ m.objective G z c := by
  have t (i) := (h.form m.a).pwr (form_psd _ hF) (form_psd _ hG) i
  rw [objective,objective]
  exact add_le_add le_rfl (add_le_add (((t 2).scale m.kpos.le).plus
    ((t 3).scale (sq_nonneg m.k)) c) le_rfl)

lemma exists_step {F : Mat ι} (h : F.PosDef) :
    ∃ G : {A : Mat ι // A.PosDef}, ∀ z : ι → ℝ,
      (∀ c, quad G.val z ≤ m.objective F z c) ∧ ∃ c, quad G.val z = m.objective F z c := by
  obtain ⟨U,hU,ho⟩ := penalized (m.toll F) (m.M • m.R) (Matrix.of m.a)ᵀ
    (m.toll_psd h.posSemidef) (m.hr.posSemidef.smul m.Mpos.le)
  refine ⟨⟨m.W+U,m.hw.add_posSemidef hU⟩,fun z => ?_⟩
  obtain ⟨hl,c,hc⟩ := ho z
  simp only [mulVec_transpose,vecMul_eq_sum,quad_smul] at hl hc
  rw [quad_plus]
  exact ⟨fun t => add_le_add le_rfl (hl t),c,congrArg (quad m.W z + ·) hc⟩

def iter : ℕ → {A : Mat ι // A.PosDef}
  | 0 => ⟨m.W,m.hw⟩
  | j+1 => (m.exists_step (iter j).property).choose

def F (j : ℕ) : Mat ι := (m.iter j).val

lemma pd (j : ℕ) : (m.F j).PosDef := (m.iter j).property

lemma psd (j : ℕ) : (m.F j).PosSemidef := (m.pd j).posSemidef

lemma start : m.F 0 = m.W := by rw [F,iter]

lemma lower (j : ℕ) (z : ι → ℝ) (c : T → ℝ) :
    quad (m.F (j+1)) z ≤ m.objective (m.F j) z c :=
  ((m.exists_step (m.iter j).property).choose_spec z).1 c

lemma attain (j : ℕ) (z : ι → ℝ) :
    ∃ c, quad (m.F (j+1)) z = m.objective (m.F j) z c :=
  ((m.exists_step (m.iter j).property).choose_spec z).2

lemma above (j : ℕ) : Dom m.W (m.F j) := by
  cases j with
  | zero => rw [start]; exact Dom.refl _
  | succ j =>
    intro z
    obtain ⟨c,hc⟩ := m.attain j z
    rw [hc,objective]
    exact le_add_of_nonneg_right (add_nonneg (quad_nonneg (m.toll_psd (m.psd j)) c)
      (mul_nonneg m.Mpos.le (quad_nonneg m.hr.posSemidef _)))

lemma increasing (j : ℕ) : Dom (m.F j) (m.F (j+1)) := by
  induction j with
  | zero => rw [start]; exact m.above 1
  | succ j ih =>
    intro z
    obtain ⟨c,hc⟩ := m.attain (j+1) z
    rw [hc]
    exact (m.lower _ _ _).trans (m.objective_mono (m.psd _) (m.psd _) ih z c)

lemma first (j : ℕ) : Dom (m.F 1) (m.F (j+1)) := by
  induction j with
  | zero => exact Dom.refl _
  | succ j ih => exact ih.trans (m.increasing _)

lemma below (j : ℕ) : Dom (m.F j) (m.W + m.M • m.R) := by
  intro z
  rw [quad_plus,quad_smul]
  cases j with
  | zero =>
    rw [start]
    exact le_add_of_nonneg_right (mul_nonneg m.Mpos.le (quad_nonneg m.hr.posSemidef z))
  | succ j =>
    have h := m.lower j z 0
    simp only [objective,linear,Pi.zero_apply,zero_smul,sum_const_zero,sub_zero] at h
    simpa only [quad,zero_dotProduct,zero_add] using h

def K (j : ℕ) : Mat T := form m.a (m.F j)

lemma K_psd (j : ℕ) : (m.K j).PosSemidef := form_psd _ (m.psd j)

lemma recursion (j : ℕ) : Dom (m.K (j+1))
    (m.K 0 + (m.k • pwr (m.K j) 2 + m.k^2 • pwr (m.K j) 3)) := by
  intro c
  rw [K,form_quad,quad_plus,K,form_quad,start]
  have h := m.lower j (linear m.a c) c
  simp only [objective,sub_self,quad,zero_dotProduct,mul_zero,add_zero] at h
  exact h

lemma K_bound {P : ℝ} (h : Dom (m.W + m.M • m.R) (P • m.W)) (j : ℕ) :
    Dom (m.K j) (P • m.K 0) := by
  intro c
  rw [quad_smul,K,K,form_quad,form_quad,start,← quad_smul]
  exact (m.below j).trans h _

def g (j : ℕ) (t : T) : ι → ℝ := root (m.psd j) *ᵥ m.a t

lemma K_gram (j : ℕ) : m.K j = gram (m.g j) := by
  have h := form_gram m.a (root (m.psd j))
  rw [root_gram] at h
  exact h

end Model
end LogRank.SongZhang.Gram
