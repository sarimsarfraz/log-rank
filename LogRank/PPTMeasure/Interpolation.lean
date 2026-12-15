module
public import LogRank.PPTMeasure.Frame
public import LogRank.PPTMeasure.Rows

/-! The analytic comparison for a single label on both vertical boundaries. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Measure
open Entropy Matrix Finset Block
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}


def value (μ : Law X) (p : X → Law K) (G : State (X × K)) (z : ℂ) (x : X) (a : ℂ) :=
  (reference (p x) a * (col G z x)ᴴ * observed μ G z x a * G.cp a * col G z x).trace

lemma unitary_left (G : State (X × K)) {a : ℂ} (ha : a.re = 0) (A : Matrix (X × K) I ℂ) :
    mass (G.cp a * A) = mass A := by
  rw [mass,hs,conjTranspose_mul,G.cp_adj,← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,
    G.cp_pair _ _ ((add_comm _ _).trans (by rw [Complex.add_conj,ha]; simp)),Matrix.mul_one]
  rfl

variable {z a : ℂ} (h : Good μ p G) (hz : z.re = 1/2)
include h hz

lemma initial (x : X) : value μ p G z x 0 = μ x := by
  rw [value,reference_zero,Matrix.one_mul,support,G.cp_zero,Matrix.mul_one]
  exact unit_col h hz x

lemma left (ha : a.re = 0) (x : X) : ‖value μ p G z x a‖ ≤ μ x := by
  have he : value μ p G z x a =
      hs (col G z x * (reference (p x) a)ᴴ)
        (observed μ G z x a * (G.cp a * col G z x)) := by
    simp only [value,hs,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [he]
  apply le_of_sq_le_sq _ (μ.nn x)
  refine (hs_cs _ _).trans ?_
  rw [reference_left _ ha,mass_col h hz,sq]
  refine mul_le_mul_of_nonneg_left ?_ (μ.nn x)
  exact (observed_left μ G z x ha _).trans_eq
    ((unitary_left G ha _).trans (mass_col h hz x))

lemma right (ha : a.re = 1/2) (x : X) : ‖value μ p G z x a‖ ≤ μ x := by
  have he : value μ p G z x a =
      hs (col G z x * (reference (p x) a)ᴴ * (col G z x)ᴴ)
        (observed μ G z x a * G.cp a) := by
    rw [value,trace_mul_comm]
    simp only [hs,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [he]
  apply le_of_sq_le_sq _ (μ.nn x)
  refine (hs_cs _ _).trans ?_
  rw [frame_mass h hz ha,observed_right h hz ha,mul_one]

end LogRank.PPT.Measure
