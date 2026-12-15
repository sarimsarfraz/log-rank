module
public import LogRank.Tangent.Operator
public import LogRank.SongZhang.Covariance

/-! The centered quadratic test for an isotropic column law. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
  {p : Law Y} {y : Y → ι → ℝ} {L : ℝ}


def centered (y : Y → ι → ℝ) : Mat ι →ₗ[ℝ] (Y → ℝ) where
  toFun A := fun j => quad A (y j) - A.trace
  map_add' A B := by ext j; rw [Pi.add_apply,quad_plus,trace_add]; ring
  map_smul' r A := by ext j; rw [Pi.smul_apply,quad_smul,trace_smul]; simp [mul_sub]

omit [Fintype Y] [DecidableEq ι] in
lemma centered_apply (A : Mat ι) (j : Y) :
    centered y A j = quad A (y j) - A.trace := rfl

variable (hp : White p y) {x u : ι → ℝ} (hx : ∀ j, (x ⬝ᵥ y j)^2 = 1)
include hp hx

lemma unit_of_sign : x ⬝ᵥ x = 1 := by
  rw [← white_quad hp x]
  simp_rw [hx]
  exact p.E_const 1

lemma killed : centered y (projector x) = 0 := by
  ext j
  rw [centered_apply,quad_projector,projector,trace_vecMulVec,unit_of_sign hp hx,hx,sub_self]
  rfl

lemma tangent_moment (hu : u ⬝ᵥ x = 0) :
    p.E (fun j => (centered y (tangent x u) j)^2) = 4*(u ⬝ᵥ u) := by
  rw [← white_quad hp u,← Law.E_mul_left]
  exact p.E_congr fun j _ => by
    rw [centered_apply,tangent_quad,tangent_trace hu,sub_zero,mul_pow,mul_pow,hx]
    ring

lemma quadratic_lower (h : Quadratic p y L) (hr : 2 ≤ Fintype.card ι) : 2 ≤ L := by
  have ht := unit_of_sign hp hx
  obtain ⟨u,hu,hn⟩ := exists_orthogonal hr ht
  have hb : p.E (fun j => (centered y (tangent x u) j)^2) ≤ L * hs2 (tangent x u) :=
    h (tangent x u)
  rw [tangent_moment hp hx hu,tangent_norm ht hu] at hb
  exact le_of_mul_le_mul_right (by linarith) hn

omit hx

def signed (hp : White p y) {s : X → ι → ℝ} (hs : ∀ i j, (s i ⬝ᵥ y j)^2 = 1) :
    Rows X ι where
  x := s
  unit i := unit_of_sign hp (hs i)

variable {s : X → ι → ℝ} (hs : ∀ i j, (s i ⬝ᵥ y j)^2 = 1)

theorem sign_growth (h : Quadratic p y L) (hl : 0 < L) :
    (signed hp hs).cloud.Growth (Fintype.card ι - 1) (4/L) := by
  refine (signed hp hs).growth (centered y) hl (fun w => p.E fun j => (w j)^2)
    (fun F => h F) (fun i => killed hp (hs i)) ?_
  intro i u hu
  exact (tangent_moment hp (hs i) hu).ge

include hs in
theorem sign_lines [Nonempty X] (h : Quadratic p y L) (hr : 2 ≤ Fintype.card ι)
    (hi : ∀ i j, i ≠ j → s i ≠ s j ∧ s i ≠ -s j) :
    2 ≤ L ∧ log (Fintype.card X:ℝ) ≤ 24*L*log (2+(Fintype.card ι:ℝ)/L)^2 := by
  have hl := quadratic_lower hp (hs (Classical.arbitrary X)) h hr
  exact ⟨hl,(sign_growth hp hs h (by linarith)).bound hl (Nat.sub_le _ _) ((signed hp hs).distinct hi)⟩

end LogRank.Tangent
