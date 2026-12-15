module
public import LogRank.ScaleModel.PackFields

/-! A single support law for all matrix observations in the comparison. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine ScaleTransfer ScaleCuts

variable {X Z U V : Type} [Fintype X] [Fintype Z] [Fintype U] [Fintype V]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

namespace ReplaceData.Checks
variable (q : b.Checks G R τ δ κ ε)
include q

lemma packBound : 2*(b.m+11:ℝ) ≤ b.largeBase G := by
  have hm := b.s.hm
  have hb := q.B1
  have h1 : 1 ≤ b.s.M+b.B₁+1 := by linarith
  refine le_trans ?_ (q.XG.trans q.GY)
  unfold baseCost
  exact (show 2*(b.m+11:ℝ) ≤ 100*(b.m+b.p+2) by linarith).trans
    (le_mul_of_one_le_right (by positivity) h1)

lemma baseY : 1 ≤ b.largeBase G := q.G1.trans q.GY

end ReplaceData.Checks

namespace Scenario

abbrev Reads (D : Scenario T C) (μ : Law X) (G : ℝ) (v : X → U → ℝ) :=
  Readable μ D.pack (b.largeBase G) 1 1 v

lemma consts (D : Scenario T C) (μ : Law X) (q : b.Checks G R τ δ κ ε)
    (y : V → ℝ) (hy : vnorm y ≤ 2) : D.Reads μ G (fun _ => y) := by
  have hh := q.packBound
  have hs : ∃ A : Matrix Unit D.Space ℝ, Op A (b.m+11) ∧
      ∀ x, A *ᵥ D.pack x = fun _ => 1 :=
    Signal.recover D.signals (.inr 0) (by positivity : 0 < (b.m+11:ℝ))
  obtain ⟨A,ha,he⟩ := hs
  have ho := Op.outer hy (show vnorm (fun _ : Unit => (1:ℝ)) ≤ 1 by simp [vnorm,dotProduct])
  refine Readable.direct ((ho.comp ha).mono (by rw [mul_one]; exact hh)) ?_
  intro x _
  rw [← mulVec_mulVec]
  have ht : A *ᵥ D.pack x = fun _ => 1 := he x
  rw [ht,outer_apply]
  simp [dotProduct]

lemma reads (D : Scenario T C) (μ : Law X) (q : b.Checks G R τ δ κ ε)
    (i : Keys T) : D.Reads μ G (D.signals i).u :=
  Signal.read _ i μ (by positivity) (by linarith only [q.packBound,Nat.cast_nonneg (α := ℝ) b.m])

structure Prepared (D : Scenario T C) (μ : Law X) (G : ℝ) : Prop where
  valid : D.Valid μ
  src : b.Source μ G D.pack

lemma Valid.prepare (h : D.Valid μ) (q : b.Checks G R τ δ κ ε) :
    ∃ ν : Law X, Shift μ ν (b.s.K^b.rate₁) ∧ D.Prepared ν G := by
  have hh := PowerLimit.basic q.widthTwo (by positivity) (h.space_card q)
  have hn : b.length ≤ b.Q := (Nat.le_add_left _ _).trans b.length_bound
  have hd := (hh.wordCard b.length).end_le (by simpa using hn : 1*b.length ≤ b.Q) q.hdim
  have hb := h.pack_unit q
  obtain ⟨ν,hν,hs,_⟩ := refresh_one b.s.reg q.main le_rfl hd (hb.power b.length)
  exact ⟨ν,hν,h.shift hν,hb.shift hν,D.consts ν q,hs⟩

namespace Prepared
variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)

include q in
lemma activeRead (D : Scenario T C) (μ : Law X) : D.Reads μ G C.u :=
  D.reads μ q (.inr 10)

include q in
lemma recordRead (D : Scenario T C) (μ : Law X) (i : T.D) :
    D.Reads μ G (T.entry i).u := D.reads μ q (.inl i)

include q in
lemma residualRead (D : Scenario T C) (μ : Law X) : D.Reads μ G D.r :=
  D.reads μ q (.inr 1)

include q in
lemma halfRead (D : Scenario T C) (μ : Law X) : D.Reads μ G (fun x => (1/2:ℝ) • D.w x) :=
  D.reads μ q (.inr 2)

include q in
lemma bothRead (D : Scenario T C) (μ : Law X) : D.Reads μ G (D.r+D.w) :=
  D.reads μ q (.inr 3)

include q in
lemma YReads (D : Scenario T C) (μ : Law X) :
    D.Reads μ G D.Y.u ∧ D.Reads μ G D.Y.h :=
  ⟨D.reads μ q (.inr 6),D.reads μ q (.inr 7)⟩

include q in
lemma lowReads (D : Scenario T C) (μ : Law X) :
    D.Reads μ G D.low.u ∧ D.Reads μ G D.low.h :=
  ⟨D.reads μ q (.inr 8),D.reads μ q (.inr 9)⟩

end Prepared
end Scenario
end LogRank.ScaleModel
