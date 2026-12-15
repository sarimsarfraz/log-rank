module
public import LogRank.SongZhang.Commutator

/-! Binary tests on a Gaussian observation. The cubic identity is exact in finite coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι T : Type} [Fintype X] [Fintype ι] [Fintype T] [DecidableEq X]

def defect (ρ : State X) (w : X → ι → ℝ) (B : X → ι × ι → ℝ) : Mat X :=
  Matrix.of fun x y => ρ.A x y * (B y ⬝ᵥ outer (w x - w y))

omit [DecidableEq X] in
lemma defect_bound (p : Law X) (w : X → ι → ℝ) {a : ℝ} (ha : 0 < a)
    (B : X → ι × ι → ℝ) (y : X) (v : X → ℝ) :
    let ρ := kernel p w ha.le
    (v ⬝ᵥ (defect ρ w B).col y)^2 ≤
      (2/a^2 * (p y * (B y ⬝ᵥ B y))) * quad ρ.A v := by
  dsimp only
  let z := fun x => w x - w y
  let u := ∑ x, ((√(p x) * env z a x) * v x) • outer (z x)
  have h := second_degree z ha.le (fun x => √(p x)) v
  change a^2 / 2 * (u ⬝ᵥ u) ≤ _ at h
  rw [show gauss z a = gauss w a from gauss_shift _ _ _] at h
  have he : v ⬝ᵥ (defect (kernel p w ha.le) w B).col y =
      √(p y) * (B y ⬝ᵥ u) := by
    simp only [u,dotProduct_sum,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
    rw [dotProduct]
    refine sum_congr rfl fun i _ => ?_
    simp only [col_apply,defect,of_apply,kernel,mask_apply,gauss_apply,env,z]
    ring
  rw [he,mul_pow,Real.sq_sqrt (p.nn _)]
  refine (mul_le_mul_of_nonneg_left (dot_cs _ _) (p.nn y)).trans ?_
  have ht := mul_le_mul_of_nonneg_left h (mul_nonneg (p.nn y) (dot_nn (B y)))
  change _ ≤ _ * quad (mask (fun x => √(p x)) (gauss w a)) v
  field_simp
  linarith

lemma defect_factor (p : Law X) (w : X → ι → ℝ) {a : ℝ} (ha : 0 < a)
    (B : X → ι × ι → ℝ) :
    let ρ := kernel p w ha.le
    ∃ E : Mat X, root ρ.psd * E = defect ρ w B ∧
      hs2 E ≤ 2/a^2 * p.E (fun y => B y ⬝ᵥ B y) := by
  let ρ := kernel p w ha.le
  let R := root ρ.psd
  let H := defect ρ w B
  let E := back R * H
  have he (y : X) : R *ᵥ E.col y = H.col y ∧
      E.col y ⬝ᵥ E.col y ≤ 2/a^2 * (p y * (B y ⬝ᵥ B y)) := by
    unfold E
    rw [col_mul]
    refine solve_bound R (mul_nonneg (by positivity) (mul_nonneg (p.nn _) (dot_nn _))) ?_
    intro v
    simp only [R,root_symm,← quad_gram,root_mul]
    exact defect_bound p w ha B y v
  refine ⟨E,?_,?_⟩
  · ext i j
    exact congrFun (he j).1 i
  rw [hs2_cols,Law.E,Finset.mul_sum]
  exact sum_le_sum fun i _ => (he i).2

def linear (g : T → ι → ℝ) (c : T → ℝ) : ι → ℝ := ∑ t, c t • g t

def cubic (g : T → ι → ℝ) (c : T → ℝ) (ij : ι × ι) : ι → ℝ :=
  ∑ t, (c t * outer (g t) ij) • g t

omit [DecidableEq X] in
lemma cubic_contract (g : T → ι → ℝ) (c : T → ℝ) (v : ι → ℝ) :
    (fun ij => cubic g c ij ⬝ᵥ v) ⬝ᵥ outer v = ∑ t, c t * (g t ⬝ᵥ v)^3 := by
  have e : (fun ij => cubic g c ij ⬝ᵥ v) = ∑ t, (c t * (g t ⬝ᵥ v)) • outer (g t) := by
    ext ij
    simp only [cubic,sum_dotProduct,smul_dotProduct,smul_eq_mul,Finset.sum_apply,Pi.smul_apply]
    exact sum_congr rfl fun i _ => by ring
  rw [e,sum_dotProduct]
  simp only [smul_dotProduct,smul_eq_mul,outer_dot]
  exact sum_congr rfl fun i _ => by ring

def centered (p : Law X) (w : X → ι → ℝ) (g : T → ι → ℝ) (c : T → ℝ) (y : X)
    (ij : ι × ι) : ℝ :=
  p.E (fun x => cubic g c ij ⬝ᵥ w x) - cubic g c ij ⬝ᵥ w y

omit [DecidableEq X] in
lemma cubic_binary (p : Law X) (w : X → ι → ℝ) (g : T → ι → ℝ) (c : T → ℝ)
    (h : ∀ t x, g t ⬝ᵥ w x = 0 ∨ g t ⬝ᵥ w x = 1) (x y : X) :
    (centered p w g c y - centered p w g c x) ⬝ᵥ outer (w x - w y) =
      linear g c ⬝ᵥ w x - linear g c ⬝ᵥ w y := by
  have e : centered p w g c y - centered p w g c x =
      fun ij => cubic g c ij ⬝ᵥ (w x - w y) := by
    ext ij
    rw [Pi.sub_apply,centered,centered,dotProduct_sub]
    ring
  rw [e,cubic_contract,← dotProduct_sub,linear,sum_dotProduct]
  refine sum_congr rfl fun t _ => ?_
  rw [smul_dotProduct,smul_eq_mul,dotProduct_sub]
  rcases h t x with hx|hx <;> rcases h t y with hy|hy <;> rw [hx,hy] <;> ring

omit [Fintype ι] in
lemma outer_sub (u v : ι → ℝ) : outer (u-v) = outer (v-u) := by
  ext ij
  simp only [outer,Pi.sub_apply]
  ring

lemma symmetric_defect (ρ : State X) (p : Law X) (w : X → ι → ℝ)
    (g : T → ι → ℝ) (c : T → ℝ) (h : ∀ t x, g t ⬝ᵥ w x = 0 ∨ g t ⬝ᵥ w x = 1) :
    let F := diagonal fun x => linear g c ⬝ᵥ w x
    let H := defect ρ w (centered p w g c)
    (ρ.A * F + H)ᵀ = ρ.A * F + H := by
  dsimp only
  ext x y
  have e := congrFun (congrFun (symm_of_psd ρ.psd) x) y
  rw [transpose_apply] at e
  simp only [transpose_apply,Matrix.add_apply,Matrix.mul_diagonal,defect,Matrix.of_apply,e]
  rw [outer_sub (w y)]
  have hc := cubic_binary p w g c h x y
  rw [sub_dotProduct] at hc
  linear_combination -ρ.A x y * hc

theorem binary_risk (p : Law X) (w : X → ι → ℝ) {a : ℝ} (ha : 0 < a)
    (g : T → ι → ℝ) (c : T → ℝ) (h : ∀ t x, g t ⬝ᵥ w x = 0 ∨ g t ⬝ᵥ w x = 1) :
    (gaussian p w ha.le).risk (fun x => linear g c ⬝ᵥ w x) ≤
      4/a^2 * ∑ ij, variance p (fun x => cubic g c ij ⬝ᵥ w x) := by
  let B := centered p w g c
  obtain ⟨E,hE,hb⟩ := defect_factor p w ha B
  have hS := symmetric_defect (kernel p w ha.le) p w g c h
  have hR := commutator_risk p _ (kernel_diag p w ha.le)
    (fun x => linear g c ⬝ᵥ w x) E (by rw [hE]; exact hS)
  refine hR.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  have he : p.E (fun x => B x ⬝ᵥ B x) =
      ∑ ij, variance p (fun x => cubic g c ij ⬝ᵥ w x) := by
    simp only [dot_sq,Law.E_sum,variance]
    refine sum_congr rfl fun _ _ => p.E_congr fun _ _ => ?_
    rw [show B = centered p w g c by rfl,centered]
    ring
  rw [he]
  ring

end LogRank.SongZhang.Gram
