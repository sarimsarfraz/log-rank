module
public import LogRank.ScaleModel.Covariance
public import LogRank.ScaleCuts.Pencils
public import LogRank.ScaleAlgebra.Wick
public import LogRank.ScaleNuclear.Dual

/-! Operator, Euclidean and tensor inequalities for the coefficient calculus. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U V W I J : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype I]
  [Fintype J] {a b c : ℝ}

@[simp] lemma vnorm_zero : vnorm (0 : V → ℝ) = 0 := by simp [vnorm]

lemma vnorm_eq_zero {v : V → ℝ} : vnorm v = 0 ↔ v = 0 := by
  refine ⟨fun h => dot_eq_zero.mp ?_, fun h => h ▸ vnorm_zero⟩
  rw [← vnorm_sq, h, sq, zero_mul]

lemma vnorm_sum {A : Type} (s : Finset A) (f : A → V → ℝ) :
    vnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vnorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (vnorm_add _ _).trans (add_le_add_right ih _)

lemma vnorm_mean {X : Type} [Fintype X] (μ : Law X) (f : X → V → ℝ) :
    vnorm (mean μ f) ≤ μ.E (fun x => vnorm (f x)) := by
  refine (vnorm_sum _ _).trans ?_
  exact sum_le_sum fun x _ => by rw [vnorm_scale, abs_of_nonneg (μ.nn x)]

lemma vnorm_prod_sub (u u' : U → ℝ) (v v' : V → ℝ) :
    vnorm (prodVec u v - prodVec u' v') ≤
      vnorm (u-u') * vnorm v + vnorm u' * vnorm (v-v') := by
  have he : prodVec u v - prodVec u' v' =
      prodVec (u-u') v + prodVec u' (v-v') := by
    funext i
    simp only [prodVec, Pi.add_apply, Pi.sub_apply]
    ring
  rw [he, ← vnorm_prod, ← vnorm_prod]
  exact vnorm_add _ _

/-- An operator bound with the nonnegativity condition included. -/
structure Op (A : Matrix V U ℝ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  bound : ScaleTransfer.Bound A a

namespace Op
variable {A B : Matrix V U ℝ} {C : Matrix U W ℝ} {E : Matrix I J ℝ}

lemma apply (h : Op A a) (v : U → ℝ) : vnorm (A *ᵥ v) ≤ a * vnorm v := h.bound v

lemma eval (h : Op A a) {v : U → ℝ} (hv : vnorm v ≤ b) :
    vnorm (A *ᵥ v) ≤ a*b :=
  (h.bound v).trans (mul_le_mul_of_nonneg_left hv h.nn)

lemma mono (h : Op A a) (ha : a ≤ b) : Op A b :=
  ⟨h.nn.trans ha, fun v => (h.bound v).trans (mul_le_mul_of_nonneg_right ha (vnorm_nn _))⟩

lemma zero (U V : Type) [Fintype U] [Fintype V] : Op (0 : Matrix V U ℝ) 0 :=
  ⟨le_rfl, by intro v; simp⟩

lemma one (V : Type) [Fintype V] [DecidableEq V] : Op (1 : Mat V) 1 :=
  ⟨zero_le_one, by intro v; simp⟩

lemma of_small (h : Small A) : Op A 1 :=
  ⟨zero_le_one, fun v => by rw [one_mul]; exact vnorm_small h v⟩

lemma small (h : Op A 1) : Small A := by
  intro v
  have hv := h.bound v
  rw [one_mul] at hv
  rw [← vnorm_sq, ← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nn _) hv _

lemma comp (h : Op A a) (g : Op C b) : Op (A * C) (a*b) := by
  refine ⟨mul_nonneg h.nn g.nn, fun v => ?_⟩
  rw [← mulVec_mulVec, mul_assoc]
  exact h.eval (g.apply v)

lemma smul (h : Op A a) (t : ℝ) : Op (t • A) (|t| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nn, fun v => ?_⟩
  rw [smul_mulVec, vnorm_scale, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.apply v) (abs_nonneg _)

lemma scale (h : Op A a) (ht : 0 ≤ b) : Op (b • A) (b*a) := by
  simpa only [abs_of_nonneg ht] using h.smul b

lemma add (h : Op A a) (g : Op B b) : Op (A+B) (a+b) := by
  refine ⟨add_nonneg h.nn g.nn, fun v => ?_⟩
  rw [add_mulVec, add_mul]
  exact (vnorm_add _ _).trans (add_le_add (h.apply v) (g.apply v))

lemma sub (h : Op A a) (g : Op B b) : Op (A-B) (a+b) := by
  refine ⟨add_nonneg h.nn g.nn, fun v => ?_⟩
  rw [sub_mulVec, add_mul]
  exact (vnorm_sub _ _).trans (add_le_add (h.apply v) (g.apply v))

lemma sum {T : Type} {s : Finset T} {A : T → Matrix V U ℝ} {r : T → ℝ}
    (h : ∀ i ∈ s, Op (A i) (r i)) : Op (∑ i ∈ s, A i) (∑ i ∈ s, r i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).nn, fun v => ?_⟩
  rw [sum_mulVec, Finset.sum_mul]
  exact (vnorm_sum _ _).trans (sum_le_sum fun i hi => (h i hi).apply v)

lemma sum_bound {T : Type} {s : Finset T} {A : T → Matrix V U ℝ}
    (h : ∀ i ∈ s, Op (A i) a) : Op (∑ i ∈ s, A i) (s.card * a) := by
  simpa only [sum_const,nsmul_eq_mul] using Op.sum (r := fun _ => a) h

lemma push {f : U → V} (h : Function.Injective f) : Op (ScaleAlgebra.push f) 1 :=
  of_small (push_small h)



lemma transpose (h : Op A a) : Op Aᵀ a := by
  refine ⟨h.nn, fun v => ?_⟩
  let w := Aᵀ *ᵥ v
  rcases (vnorm_nn w).eq_or_lt with hw|hw
  · exact hw.symm.le.trans (mul_nonneg h.nn (vnorm_nn _))
  apply le_of_mul_le_mul_right _ hw
  change vnorm w * vnorm w ≤ a * vnorm v * vnorm w
  rw [← sq, vnorm_sq]
  calc
    w ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := (mv_dot _ _ _).symm
    _ ≤ vnorm v * (a * vnorm w) := (le_abs_self _).trans
      ((dot_bound _ _).trans (mul_le_mul_of_nonneg_left (h.apply _) (vnorm_nn v)))
    _ = _ := by ring

lemma quad (h : Op A a) (v : U → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ a^2 * (v ⬝ᵥ v) := by
  rw [← vnorm_sq, ← vnorm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (vnorm_nn _) (h.apply v) _

lemma hs_left (h : Op A a) (C : Matrix U W ℝ) : hs2 (A*C) ≤ a^2 * hs2 C := by
  rw [hs2_cols, hs2_cols, Finset.mul_sum]
  exact sum_le_sum fun j _ => h.quad (C.col j)

lemma hs_right (h : Op A a) (C : Matrix W V ℝ) : hs2 (C*A) ≤ a^2 * hs2 C := by
  rw [← hs2_transpose, transpose_mul, ← hs2_transpose C]
  exact h.transpose.hs_left _

lemma hs_bound (h : Op A a) : hs2 A ≤ Fintype.card V * a^2 := by
  have ht := h.hs_right (1 : Mat V)
  simpa [hs2_trace, mul_comm] using ht

lemma kron (h : Op A a) (g : Op E b) : Op (A ⊗ₖ E) (a*b) := by
  refine ⟨mul_nonneg h.nn g.nn, fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (mul_nonneg h.nn g.nn) (vnorm_nn _)), mul_pow, vnorm_sq,
    ← asMat_cost, ← asMat_cost, asMat_mul]
  calc
    _ ≤ b^2 * hs2 (A * asMat v) := g.transpose.hs_right _
    _ ≤ b^2 * (a^2 * hs2 (asMat v)) := mul_le_mul_of_nonneg_left (h.hs_left _) (sq_nonneg _)
    _ = _ := by ring

lemma on_left (h : Op A 1) (g : Op C b) : Op (A * C) b := by
  simpa only [one_mul] using h.comp g

lemma on_right (h : Op A a) (g : Op C 1) : Op (A * C) a := by
  simpa only [mul_one] using h.comp g

lemma inject (v : V → ℝ) (U : Type) [Fintype U] [DecidableEq U] :
    Op (CubeJets.inject v (1 : Mat U)) (vnorm v) := by
  refine ⟨vnorm_nn _, fun u => ?_⟩
  have he : CubeJets.inject v (1 : Mat U) *ᵥ u = prodVec v u := by
    ext i
    simp [mulVec_apply, dotProduct, CubeJets.inject, Matrix.one_apply, prodVec]
  rw [he, vnorm_prod]

end Op
end LogRank.ScaleModel
