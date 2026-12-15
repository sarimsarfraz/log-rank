module
public import LogRank.ScaleModel.Source

/-! Packing all primitive fields of one replacement into a common unit vector. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine
structure Signal (X : Type) where
  V : Type
  fv : Fintype V
  u : X → V → ℝ

attribute [instance] Signal.fv

variable {X Z V I : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype I]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {G R τ δ κ ε N : ℝ}

def signal (u : X → V → ℝ) : Signal X := ⟨V,inferInstance,u⟩

namespace Signal
variable (s : I → Signal X)

abbrev Space := Σ i, (s i).V

def packed (N : ℝ) (x : X) : Space s → ℝ :=
  joinVec (fun _ => N⁻¹) (fun i => (s i).u x)

lemma packed_unit (hN : 1 ≤ N) (hI : (Fintype.card I:ℝ) ≤ N)
    (hu : ∀ i, Bdd μ (s i).u 1) : Bdd μ (packed s N) 1 :=
  fun x hx => joinVec_unit hN hI (fun i => hu i x hx)

omit [Fintype X] in
lemma recover (i : I) (hN : 0 < N) :
    ∃ A : Matrix (s i).V (Space s) ℝ, Op A N ∧ ∀ x, A *ᵥ packed s N x = (s i).u x :=
  ⟨N • pick (fun i => (s i).V) i,((pick_op _ _).scale hN.le).mono (by rw [mul_one]),
    fun x => pick_join_scaled i _ hN⟩

lemma read (i : I) (μ : Law X) (hN : 0 < N) (hR : N ≤ R) :
    Readable μ (packed s N) R 1 1 (s i).u := by
  obtain ⟨A,ha,h⟩ := recover s i hN
  exact Readable.direct (ha.mono hR) (fun x _ => h x)

end Signal

namespace Scenario
variable (D : Scenario T C)

abbrev Keys (T : Tape X Z b.p) := T.D ⊕ Fin 11

def signals : Keys T → Signal X :=
  Sum.elim (fun i => signal (T.entry i).u)
    ![signal (scalarOne X), signal D.r, signal (fun x => (1/2:ℝ) • D.w x),
      signal (D.r+D.w), signal (D.normalized .F), signal (D.normalized .G),
      signal D.Y.u, signal D.Y.h, signal D.low.u, signal D.low.h, signal C.u]

abbrev Space := Signal.Space D.signals
def pack := Signal.packed D.signals (b.m+11)

variable {D}

lemma Valid.key_card (h : D.Valid μ) : (Fintype.card (Keys T):ℝ) ≤ b.m+11 := by
  simp only [Keys,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add (Nat.cast_le.mpr h.count) le_rfl

lemma Valid.units (h : D.Valid μ) (q : b.Checks G R τ δ κ ε) :
    ∀ i, Bdd μ (D.signals i).u 1 := by
  rintro (i|i)
  · exact (h.records i).unit
  fin_cases i
  · exact scalarOne_unit _
  · exact h.residual
  · exact h.half
  · exact h.combined
  · exact h.unit q (t := .F) trivial
  · exact h.unit q (t := .G) trivial
  · exact h.Y.unit
  · exact h.Y.last
  · exact h.low.unit
  · exact h.low.last
  · exact h.chart.unit

lemma Valid.dims (h : D.Valid μ) (q : b.Checks G R τ δ κ ε) :
    ∀ i, (Fintype.card (D.signals i).V:ℝ) ≤ b.d+b.e+b.h+b.z+1 := by
  have hd : b.d ≤ b.d+b.e+b.h+b.z+1 := by linarith only [q.he,q.hh,q.hz]
  have he : b.e ≤ b.d+b.e+b.h+b.z+1 := by linarith only [q.hd,q.hh,q.hz]
  have hv := h.input.trans (show b.h ≤ b.d+b.e+b.h+b.z+1 by linarith only [q.hd,q.he,q.hz])
  have hz := h.output.trans (show b.z ≤ b.d+b.e+b.h+b.z+1 by linarith only [q.hd,q.he,q.hh])
  rintro (i|i)
  · exact (h.records i).dim.trans hd
  fin_cases i
  · exact (show (Fintype.card Unit:ℝ) ≤ _ by simp; linarith only [q.hd,q.he,q.hh,q.hz])
  · exact hv
  · exact hv
  · exact hv
  · exact hz
  · exact hz
  · exact h.Y.low.trans hd
  · exact h.Y.high.trans he
  · exact h.low.low.trans hd
  · exact h.low.high.trans he
  · exact h.chart.dim.trans hd

lemma Valid.space_card (h : D.Valid μ) (q : b.Checks G R τ δ κ ε) :
    (Fintype.card D.Space:ℝ) ≤ b.width := by
  have hnn := q.width_sum_limit.nn
  exact (sum_dim hnn h.key_card (h.dims q)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hnn)

lemma Valid.pack_unit (h : D.Valid μ) (q : b.Checks G R τ δ κ ε) : Bdd μ D.pack 1 :=
  Signal.packed_unit _ (by linarith) h.key_card (h.units q)

end Scenario
end LogRank.ScaleModel
