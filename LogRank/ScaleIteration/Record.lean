module

public import LogRank.ScaleIteration.Start

/-!
# Propagating all recorded charts through a dimension step
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

variable {X : Type} [Fintype X] {F : Collection X} {μ ν ρ : Law X}
  {b : Pass} {k : ℕ} {T : Tape X F.Z b.p} {f g : X → F.Z → ℝ}

lemma chart_weaken {Z : Type} [Fintype Z] {p : ℕ} {C : Chart X Z p}
    {d P S d' P' S' M c : ℝ}
    (h : C.Valid μ d P S M) (hc : Shift μ ν c) (hd : d ≤ d') (hp : P ≤ P')
    (hs : 0 ≤ S) (hs' : S ≤ S') : C.Valid ν d' P' S' M :=
  ⟨h.dim.trans hd,h.unit.shift hc,fun x hx => (h.caps x (hc.support hx)).mono hp hs hs',
    fun x hx => h.bounded x (hc.support hx)⟩

lemma State.count_le (h : State b μ k T f) : Fintype.card T.D ≤ b.n :=
  (Nat.le_add_right _ _).trans h.count

lemma record (ha : Advance) (hr : b.Ready replacementCheck)
    (s : State b μ k T f) (hk : b.mid < k) (hk' : k ≤ b.n) :
    ∃ (ν : Law X) (g : X → F.Z → ℝ) (C : Chart X F.Z b.p)
      (Γ : Mat C.H) (hp : Γ.PosSemidef),
      Shift μ ν (b.s.K^(b.rate k+2*b.gap)) ∧
      State b ν (k-1) (extend T C) g ∧
      (b.step k hk hk').Compares ν T f g (F.retained b.mid b.W) C hp := by
  obtain ⟨w,hw⟩ := hr.steps k hk hk'
  have hw' : 1 ≤ b.W := (by norm_num : (1:ℝ) ≤ 2).trans b.hw
  obtain ⟨ν,g,C,Γ,hp,hν,hg,hg',hz,hC,hcomp⟩ :=
    ha hw (μ := μ) T f (F.retained b.mid b.W) (output_size hr s.valid) s.count_le
      s.recorded s.retained (retained_unit s.valid hw' _) s.high s.bound
  change Chart X F.Z b.p at C
  refine ⟨ν,g,C,Γ,hp,hν,?_,hcomp⟩
  have hd : width b k ≤ width b (k-1) :=
    mul_le_mul_of_nonneg_right hw.growW (pow_nonneg (zero_le_one.trans b.s.ht) _)
  have hs : 0 ≤ (b.tier k).S := zero_le_one.trans (b.tier k).hS
  refine ⟨valid_shift s.valid hν,?_,?_,?_,
    (s.retained.shift hν).mono hd le_rfl hw.growP hs hw.growS,hg,hg'⟩
  · rw [extend_card T C]
    have hh := s.count
    omega
  · rintro (_|i)
    · exact hz
    exact s.last i
  rintro (_|i)
  · exact chart_weaken hC (Shift.refl ν) hd hw.growP hs hw.growS
  exact chart_weaken (s.recorded i) hν hd hw.growP hs hw.growS

end LogRank.ScaleIteration
