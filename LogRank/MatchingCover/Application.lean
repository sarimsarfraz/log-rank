module
public import LogRank.MatchingCover.Affine

/-!
# Communication from a Boolean row-hull model

The representation is by inverse affine maps on the two polytopes.
Row labels can be zero and one or the two signs. All costs use the
real rank of the original communication sign matrix.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover
open Matching
open scoped Classical

variable {V E X Y : Type} {n : ℕ}

private lemma announce {f : X → Y → Fin 2} (h : ValueProtocol f n) :
    Protocol (fun x y => decide (f x y = 1)) n := by
  induction h with
  | leaf v k => exact .leaf _ k
  | alice q H k _ ih => exact .alice q (fun i x y => decide (H i x y = 1)) k ih
  | bob q H k _ ih => exact .bob q (fun i x y => decide (H i x y = 1)) k ih

def matrixRank [Fintype Y] (f : X → Y → Bool) :=
  (Matrix.of fun x y => sign (f x y)).rank

def bit (v : Bool) : ℝ := if v then 1 else 0

variable [Fintype V] [Fintype E] [Fintype X] [Fintype Y]
  (htriple : TripleBound) (G : Network V E) (hcert : Certificates G)
include htriple hcert

/-- A row pattern may use any two ordered real labels. The matrix rank
always uses the ±1 convention of the communication problem. -/
theorem row_hull (f : X → Y → Bool) {c : Bool → ℝ} (hc : c false < c true)
    (h : HullModel G f c) :
    Protocol f (2904*(Nat.clog 2 (2+matrixRank f))^2) := by
  have hd : dim G ≤ matrixRank f := dim_le_rank h
  obtain ⟨P,Q,h⟩ := h
  have hP := h.vertices (binary_points G) zero_le_one
  have hQ := h.symm.vertices (binary_rows c f) hc.le
  have hex (x : X) : ∃ M, IsPerfect G M ∧ vec M = Q (row c f x) :=
    hQ (Set.mem_range_self x)
  choose M hm he using hex
  have hrow (x : X) : P (vec (M x)) = row c f x := by
    rw [he]
    exact h.right (subset_convexHull ℝ _ (Set.mem_range_self _))
  have hv := evaluate_maps htriple G hcert (b := 1) le_rfl M (column c P)
    hm (column_score hc hP)
  have heq : (fun x y => decide (column c P y (M x) = 1)) = f := by
    funext x y
    simp only [column,hrow,row]
    cases f x y <;> simp [hc.ne]
  have hp := announce hv
  rw [heq] at hp
  refine hp.mono ?_
  rw [cost,one_pow,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.clog_mono_right _ (Nat.add_le_add_left hd _)) _)

/-- The zero-one Boolean row pattern formulation. -/
theorem boolean_rows (f : X → Y → Bool) (h : HullModel G f bit) :
    Protocol f (2904*(Nat.clog 2 (2+matrixRank f))^2) :=
  row_hull htriple G hcert f (by norm_num [bit]) h

/-- The signed Boolean row pattern formulation. -/
theorem sign_rows (f : X → Y → Bool) (h : HullModel G f sign) :
    Protocol f (2904*(Nat.clog 2 (2+matrixRank f))^2) :=
  row_hull htriple G hcert f (by norm_num [sign]) h

end LogRank.MatchingCover
