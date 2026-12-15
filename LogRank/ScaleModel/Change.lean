module
public import LogRank.CubeJets.Norm
public import LogRank.CubeJets.Polar
public import LogRank.Stretched.Events

/-! Changes of finite laws measured by a pointwise likelihood ratio. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy CubeJets SongZhang SongZhang.Gram Finset Real
open scoped Classical Matrix

variable {X V : Type} [Fintype X] [Fintype V] {μ ν ρ : Law X} {a b c : ℝ}

/-- A log likelihood bound, also at the zero-mass points of the initial law. -/
def Shift (μ ν : Law X) (a : ℝ) : Prop := ∀ x, ν x ≤ exp a * μ x

lemma Shift.refl (μ : Law X) : Shift μ μ 0 := by
  intro x
  rw [exp_zero, one_mul]

lemma Shift.mono (h : Shift μ ν a) (hab : a ≤ b) : Shift μ ν b :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hab) (μ.nn x))

lemma Shift.trans (h : Shift μ ν a) (g : Shift ν ρ b) : Shift μ ρ (a+b) := by
  intro x
  rw [add_comm, exp_add, mul_assoc]
  exact (g x).trans (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le)

lemma Shift.step (h : Shift μ ν a) (g : Shift ν ρ b) (hcost : a+b ≤ c) : Shift μ ρ c :=
  (h.trans g).mono hcost

lemma Shift.support (h : Shift μ ν a) {x : X} (hx : 0 < ν x) : 0 < μ x :=
  pos_of_mul_pos_right (hx.trans_le (h x)) (exp_pos _).le

lemma Shift.prob (h : Shift μ ν a) (P : X → Prop) : ν.prob P ≤ exp a * μ.prob P := by
  rw [Law.prob, Law.prob, mul_sum]
  exact sum_le_sum fun x _ => by split; exact h x; rw [mul_zero]

lemma Shift.condition {P : X → Prop} (hp : exp (-a) ≤ μ.prob P) :
    Shift μ (μ.condition P) a := by
  intro x
  refine (μ.condition_dom P ((exp_pos _).trans_le hp) x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (μ.nn x)
  simpa only [one_div, exp_neg, inv_inv] using one_div_le_one_div_of_le (exp_pos _) hp

lemma Shift.on_set {P : X → Prop} (hp : exp (-a) ≤ μ.prob P) :
    ∃ ν : Law X, Shift μ ν a ∧ ∀ x, 0 < ν x → P x :=
  ⟨μ.condition P, Shift.condition hp, fun x hx =>
    ((μ.condition_pos_iff P ((exp_pos _).trans_le hp) x).mp hx).2⟩

lemma Shift.on_weight {P : X → Prop} (ha : 0 < a) (hp : a⁻¹ ≤ μ.prob P) :
    ∃ ν : Law X, Shift μ ν (log a) ∧ ∀ x, 0 < ν x → P x :=
  Shift.on_set (by rwa [exp_neg, exp_log ha])

/-- A one-sided mean gap lets us retain a support on which every test passes. -/
lemma Shift.of_gap (μ : Law X) (f : X → ℝ) {t d L : ℝ}
    (hd : 0 < d) (hL : 0 < L) (h : t+d ≤ μ.E f)
    (hmax : ∀ x, 0 < μ x → f x ≤ t+L) :
    ∃ ν : Law X, Shift μ ν (log (L / d)) ∧ ∀ x, 0 < ν x → t ≤ f x := by
  apply Shift.on_weight (div_pos hL hd)
  rw [inv_div, div_le_iff₀ hL, mul_comm, ← add_le_add_iff_left t]
  refine h.trans ?_
  rw [Law.prob_E, ← Law.E_mul_left, ← μ.E_const t, ← Law.E_add]
  refine μ.E_mono fun x hx => ?_
  split
  · rw [mul_one]
    exact hmax x hx
  · next hn => rw [mul_zero, add_zero]; rw [Law.E_const] at hn; exact le_of_not_ge hn

/-- Pointwise Euclidean bound on the current support. -/
def Bdd (μ : Law X) (v : X → V → ℝ) (b : ℝ) : Prop :=
  ∀ x, 0 < μ x → vnorm (v x) ≤ b

lemma Bdd.shift {v : X → V → ℝ} (h : Bdd μ v b) (g : Shift μ ν a) : Bdd ν v b :=
  fun x hx => h x (g.support hx)

lemma Bdd.mono {v : X → V → ℝ} (h : Bdd μ v b) (g : b ≤ c) : Bdd μ v c :=
  fun x hx => (h x hx).trans g

lemma vnorm_add (v w : V → ℝ) : vnorm (v + w) ≤ vnorm v + vnorm w := by
  rw [vnorm_iff (add_nonneg (vnorm_nn _) (vnorm_nn _)), add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_comm w v, add_sq, vnorm_sq, vnorm_sq]
  linarith only [(le_abs_self _).trans (dot_bound v w)]

lemma vnorm_neg (v : V → ℝ) : vnorm (-v) = vnorm v := by
  simpa using vnorm_scale (-1) v

lemma vnorm_sub (v w : V → ℝ) : vnorm (v - w) ≤ vnorm v + vnorm w := by
  simpa only [sub_eq_add_neg, vnorm_neg] using vnorm_add v (-w)

lemma vnorm_small {U : Type} [Fintype U] {A : Matrix U V ℝ} (h : Small A) (v : V → ℝ) :
    vnorm (A *ᵥ v) ≤ vnorm v :=
  sqrt_le_sqrt (h v)

lemma Bdd.sub {v w : X → V → ℝ} (h : Bdd μ v a) (g : Bdd μ w b) :
    Bdd μ (v - w) (a+b) :=
  fun x hx => (vnorm_sub _ _).trans (add_le_add (h x hx) (g x hx))

lemma Bdd.add {v w : X → V → ℝ} (h : Bdd μ v a) (g : Bdd μ w b) :
    Bdd μ (v + w) (a+b) :=
  fun x hx => (vnorm_add _ _).trans (add_le_add (h x hx) (g x hx))

lemma Bdd.smul {v : X → V → ℝ} (h : Bdd μ v b) (a : ℝ) :
    Bdd μ (a • v) (|a| * b) := by
  intro x hx
  rw [Pi.smul_apply, vnorm_scale]
  exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg a)

lemma Bdd.dot {v w : X → V → ℝ} (h : Bdd μ v a) (g : Bdd μ w b) (x : X) (hx : 0 < μ x) :
    |v x ⬝ᵥ w x| ≤ a*b :=
  (dot_bound _ _).trans
    (mul_le_mul (h x hx) (g x hx) (vnorm_nn _) ((vnorm_nn _).trans (h x hx)))

end LogRank.ScaleModel
