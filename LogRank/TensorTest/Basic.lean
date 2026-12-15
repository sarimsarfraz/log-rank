module

public import LogRank.Fusion.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Finite random tests in Hilbert spaces

The test coordinates are real. The output can be any real Hilbert space,
including a complex Hilbert space viewed over the reals. Thresholds and
energies refer to squared norms throughout.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

open Parent

/-- A finite probability space carrying a test vector. -/
structure Probe (I : Type) where
  Ω : Type
  [finite : Fintype Ω]
  p : Ω → ℝ
  law : IsLaw p
  g : Ω → I → ℝ

attribute [instance] Probe.finite

variable {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Sum of squared lengths of the input vectors. -/
def energy (v : I → V) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- Contract a family of vectors against a real test vector. -/
def contract (g : I → ℝ) (v : I → V) : V := ∑ i, g i • v i

omit [InnerProductSpace ℝ V] in
lemma energy_nn (v : I → V) : 0 ≤ energy v :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma contract_add (g h : I → ℝ) (v : I → V) :
    contract (fun i => g i + h i) v = contract g v + contract h v := by
  simp only [contract, add_smul, sum_add_distrib]

lemma contract_scale (c : ℝ) (g : I → ℝ) (v : I → V) :
    contract (fun i => c * g i) v = c • contract g v := by
  simp only [contract, smul_sum, mul_smul]

lemma norm_scale_sq (c : ℝ) (x : V) : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Second moment bounded by a constant times the input energy. -/
def Bounded (P : Probe I) (C : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : I → V),
    avg P.p (fun ω => ‖contract (P.g ω) v‖ ^ 2) ≤ C * energy v

/-- A relative small-ball estimate, uniform over the input family and
the output space. For the construction we prove the estimate even at
a ball centered at an arbitrary fixed point. -/
def Thin (P : Probe I) (δ ε : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : I → V), 0 < energy v →
    ∀ z : V, avg P.p (fun ω => mark (‖z + contract (P.g ω) v‖ ^ 2 ≤ δ * energy v)) ≤ ε

/-- The estimate centered at the origin is stable under tensor products,
including the empty product, whose contraction is deterministic. -/
def Small (P : Probe I) (δ ε : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : I → V), 0 < energy v →
    avg P.p (fun ω => mark (‖contract (P.g ω) v‖ ^ 2 ≤ δ * energy v)) ≤ ε

lemma Thin.small {P : Probe I} {δ ε : ℝ} (h : Thin P δ ε) : Small P δ ε := by
  intro V _ _ v hv
  simpa only [zero_add] using h V v hv 0

structure Good (P : Probe I) (δ ε : ℝ) : Prop where
  bounded : Bounded P 1
  small : Small P δ ε

variable {A B : Type} [Fintype A] [Fintype B]

lemma law_pair {p : A → ℝ} {q : B → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    IsLaw (fun x : A × B => p x.1 * q x.2) := by
  refine ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
  simp only [Fintype.sum_prod_type, ← mul_sum, hq.2, mul_one, hp.2]

def fair (_ : Bool) : ℝ := 1 / 2

lemma law_fair : IsLaw fair := by
  refine ⟨fun _ => by norm_num [fair], ?_⟩
  norm_num [fair, Fintype.sum_bool]

lemma avg_fair (F : Bool → ℝ) : avg fair F = (F true + F false) / 2 := by
  rw [avg, Fintype.sum_bool]
  unfold fair
  ring

def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sign_true : sign true = 1 := rfl
@[simp] lemma sign_false : sign false = -1 := rfl

lemma avg_sq_sign (x y : V) :
    avg fair (fun b => ‖x + sign b • y‖ ^ 2) = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [avg_fair]
  simp only [sign_true, sign_false, one_smul, neg_smul, ← sub_eq_add_neg,
    norm_add_sq_real, norm_sub_sq_real]
  ring

end LogRank.TensorTest
