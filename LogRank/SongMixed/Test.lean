module
public import LogRank.SongMixed.Minimax

/-!
# From frequent witnesses to a simultaneous test

A failed side supplies a choice at every bad point. At other points we take
zero coefficients. In particular the original input law and its undisturbed
second and fourth moment estimates continue to hold.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Mix
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Ω]

def slices (σ : ι → ℝ) (a : X → ι → ℝ) (c : Matrix ι X ℝ) (i : ι) : Mat ι :=
  squareList a c i * diagInv σ

def energy (N : ι → Mat ι) : Mat ι := ∑ i, (N i)ᵀ * N i

omit [DecidableEq ι] in
lemma energy_quad (N : ι → Mat ι) (v : ι → ℝ) :
    quad (energy N) v = ∑ i, ∑ j, ((N i *ᵥ v) j)^2 := by
  rw [energy,quad_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [quad,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [dotProduct,sq]

private lemma energy_trace (σ : ι → ℝ) (a : X → ι → ℝ)
    (c : Matrix ι X ℝ) (Q : State ι) :
    (energy (slices σ a c) * Q.A).trace =
      ∑ i, (squareList a c i * diagInv σ * Q.A * diagInv σ * squareList a c i).trace := by
  rw [energy,Finset.sum_mul,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht : (squareList a c i)ᵀ = squareList a c i := by
    simp only [squareList,transpose_sum,transpose_smul,projector,transpose_vecMulVec]
  have hd : (diagInv σ)ᵀ = diagInv σ := by simp [diagInv]
  rw [slices,transpose_mul,ht,hd,Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Bounds which hold both for a witness at a bad point and for the zero list. -/
structure Bounds (σ : ι → ℝ) (V : ℝ) (B : Mat ι) : Prop where
  dual : ∀ H : Mat ι, (∀ v, (H *ᵥ v) ⬝ᵥ (H *ᵥ v) ≤ v ⬝ᵥ v) → |(H * B).trace| ≤ 2
  size : V * hs2 B ≤ 1/10^5
  weight : (∑ i, ∑ j, (B i j)^2 / σ j) ≤ 1/10^5

omit [DecidableEq ι] in
lemma bounds_zero (σ : ι → ℝ) (V : ℝ) : Bounds σ V 0 := by
  constructor
  · intro H _
    simp
  · norm_num [hs2]
  · norm_num

structure Test (Ω ι : Type) [Fintype Ω] where
  p : Law Ω
  vec : Ω → ι → ℝ
  B : Ω → Mat ι
  N : Ω → ι → Mat ι

namespace Test
variable (D : Test Ω ι)

def Tied (u : X → ι → ℝ) (σ : ι → ℝ) : Prop :=
  ∀ w, ∃ (x : X) (c : Matrix ι X ℝ), D.vec w = u x ∧
    D.B w = linearList (difference σ u x) c ∧ D.N w = slices σ (difference σ u x) c

structure Good (σ : ι → ℝ) (V : ℝ) : Prop where
  white : White D.p D.vec
  variance : Quadratic D.p D.vec V
  bounds : ∀ w, Bounds σ V (D.B w)
  signal : 9/40 ≤ D.p.E (fun w => (D.B w).trace)
  direction : ∀ v, (Fintype.card ι:ℝ) * D.p.E (fun w => quad (energy (D.N w)) v)
      ≤ 11/10^6 * (v ⬝ᵥ v)

end Test

private def Choices (μ : Law X) (u : X → ι → ℝ) (σ : ι → ℝ) (V : ℝ) :=
  { c : X → Matrix ι X ℝ //
    (∀ x, Bounds σ V (linearList (difference σ u x) (c x))) ∧
    9/40 ≤ μ.E (fun x => (linearList (difference σ u x) (c x)).trace) }

private def cost (μ : Law X) (u : X → ι → ℝ) (σ : ι → ℝ) {V : ℝ}
    (c : Choices μ u σ V) : Mat ι :=
  (Fintype.card ι:ℝ) • ∑ x, μ x • energy (slices σ (difference σ u x) (c.val x))

private lemma cheap (μ : Law X) (u : X → ι → ℝ) (σ : ι → ℝ) {V : ℝ}
    (h : ¬ Side μ u σ V) (Q : State ι) :
    ∃ c : Choices μ u σ V, (cost μ u σ c * Q.A).trace ≤ 1/10^5 := by
  have hp : 1/4 < μ.prob (Bad u σ V Q) := lt_of_not_ge (fun he => h ⟨Q,he⟩)
  have hx (x : X) :
      ∃ c : Matrix ι X ℝ, Bounds σ V (linearList (difference σ u x) c) ∧
        (9/10) * (if Bad u σ V Q x then 1 else 0) ≤ (linearList (difference σ u x) c).trace ∧
        (Fintype.card ι:ℝ) * (energy (slices σ (difference σ u x) c) * Q.A).trace ≤ 1/10^5 := by
    by_cases hb : Bad u σ V Q x
    · rw [ite_eq_left hb,mul_one]
      obtain ⟨c,h₁,h₂,h₃,h₄,h₅⟩ := hb
      exact ⟨c,⟨h₂,h₃,h₄⟩,h₁,by rw [energy_trace]; exact h₅⟩
    · have hB : linearList (difference σ u x) (0 : Matrix ι X ℝ) = 0 := by
        ext i j
        simp [linearList]
      refine ⟨0,?_,?_,?_⟩
      · rw [hB]
        exact bounds_zero _ _
      · simp only [ite_eq_right hb,mul_zero,hB,trace_zero,le_refl]
      · norm_num [slices,energy,squareList]
  choose c hc ht hq using hx
  have hl : 9/40 ≤ μ.E (fun x => (linearList (difference σ u x) (c x)).trace) := by
    have hl := μ.E_mono (fun x _ => ht x)
    rw [Law.E_mul_left,← Law.prob_E] at hl
    linarith
  refine ⟨⟨c,hc,hl⟩,?_⟩
  have h := μ.E_le_of_forall_le (fun x _ => hq x)
  rw [Law.E_mul_left] at h
  simpa only [cost,Matrix.smul_mul,Finset.sum_mul,trace_smul,trace_sum,
    smul_eq_mul,Law.E] using h

theorem exists_test (μ : Law X) (u : X → ι → ℝ) (σ : ι → ℝ) {V : ℝ}
    (hd : 0 < Fintype.card ι) (hw : White μ u) (hv : Quadratic μ u V) (h : ¬ Side μ u σ V) :
    ∃ (Ω : Type) (_ : Fintype Ω) (D : Test Ω ι), D.Tied u σ ∧ D.Good σ V := by
  obtain ⟨J,hJ,p,c,hc⟩ := minimax (cost μ u σ) (by exact_mod_cast hd)
    (b := 1/10^5) (δ := 1/10^6) (by norm_num) (cheap μ u σ h)
  let D : Test (J × X) ι :=
    { p := p.joint fun _ => μ
      vec := fun w => u w.2
      B := fun w => linearList (difference σ u w.2) ((c w.1).val w.2)
      N := fun w => slices σ (difference σ u w.2) ((c w.1).val w.2) }
  refine ⟨J × X,inferInstance,D,fun w => ⟨w.2,(c w.1).val w.2,rfl,rfl,rfl⟩,?_⟩
  constructor
  · refine Eq.trans (b := second μ u) ?_ hw
    ext i j
    simp only [second,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,D]
    change (p.joint fun _ => μ).E (fun w => projector (u w.2) i j) = _
    simp only [Law.E_joint,Law.E_const]
    rfl
  · intro F
    simp only [D,Law.E_joint,Law.E_const]
    exact hv F
  · exact fun w => (c w.1).property.1 w.2
  · simp only [D,Law.E_joint]
    exact p.le_E_of_forall_le fun j _ => (c j).property.2
  · intro v
    change _ * (p.joint fun _ => μ).E _ ≤ _
    rw [Law.E_joint,← Law.E_mul_left]
    have h := hc v
    rw [show (1:ℝ)/10^5 + 1/10^6 = 11/10^6 by norm_num] at h
    simpa only [D,cost,quad_smul,quad_sum,Law.E] using h

end LogRank.SongZhang.Mix
