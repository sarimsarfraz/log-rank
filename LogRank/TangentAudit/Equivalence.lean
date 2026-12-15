module
public import LogRank.PaperAudit.Equivalence
public import LogRank.ScaleAsymptotic.Matrices
public import LogRank.TangentSpec

/-! The stronger bound at the actual rank of a literal two-valued matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentAudit
open Matrix Finset Real Filter Asymptotics PaperAudit ScaleAsymptotic
open scoped Classical Topology

variable {C c : ℝ}

/-- Independent formulation using literal entries and optimal binary trees. -/
def Literal : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧ ∀ a b : ℝ, a ≠ b →
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
    (∀ x y, M x y = a ∨ M x y = b) →
    let B := exp (C * (log (2 + (M.rank:ℝ))) ^ (1-c))
    (D (fun x y => decide (M x y = b)) : ℝ) ≤ B ∧ MatrixRectangle M B

def ZeroOne : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
    ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (M : Matrix X Y ℝ),
    (∀ x y, M x y = 0 ∨ M x y = 1) →
    (D (readBit M) : ℝ) ≤ exp (C * (log (2 + (M.rank:ℝ))) ^ (1-c))

theorem literal (h : TangentBound) : Literal := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := h
  refine ⟨C,c,hC,hc,hc',?_⟩
  intro a b hab X Y _ _ M hm B
  let g (t : Bool) := if t then b else a
  let f (x : X) (y : Y) := decide (M x y = b)
  have hg : Function.Injective g := by
    rintro (_|_) (_|_) <;> simp [g,hab,Ne.symm hab]
  have he : (Matrix.of fun x y => g (f x y)) = M := by
    ext x y
    rcases hm x y with he|he <;> simp [g,f,he,hab]
  obtain ⟨⟨n,hp,hn⟩,hr⟩ := h g hg f
  have hj := of_joint g hr
  rw [he] at hn hj
  exact ⟨(Nat.cast_le.mpr (optimal.mp hp)).trans hn,hj⟩

theorem restrict (h : Literal) : ZeroOne := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := h
  exact ⟨C,c,hC,hc,hc',fun M hm => (h 0 1 zero_ne_one M hm).1⟩

lemma increase {r s : ℝ} (hC : 0 < C) (hc : c < 1) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : log (2+r) ≤ 2 * log (2+s)) :
    tangentRate C c r ≤ tangentRate (C * 2 ^ (1-c)) c s := by
  unfold tangentRate
  apply Real.exp_le_exp.mpr
  have hp := log_nonneg (by linarith : 1 ≤ 2+r)
  have hq := log_nonneg (by linarith : 1 ≤ 2+s)
  rw [mul_assoc,← Real.mul_rpow (by norm_num) hq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp h (sub_nonneg.mpr hc.le)) hC.le

theorem extend : ZeroOne → TangentBound := by
  rintro ⟨C,c,hC,hc,hc',h⟩
  refine ⟨C*2^(1-c),c,by positivity,hc,hc',?_⟩
  intro X Y _ _ g hg f r
  have hb : (D f:ℝ) ≤ tangentRate (C*2^(1-c)) c r := by
    rcases isEmpty_or_nonempty (X × Y) with he|he
    · rw [(empty_cases g f he).2.1,Nat.cast_zero]
      exact (exp_pos _).le
    let : Nonempty X := he.map Prod.fst
    let : Nonempty Y := he.map Prod.snd
    have ht := h (code bit f) (code_bit f)
    rw [read_bit] at ht
    refine ht.trans (increase hC hc' (by positivity) (by positivity) ?_)
    apply log_shift (by positivity) (by positivity)
    exact_mod_cast rank_le_succ f hg bit
  have ht : Protocol f (D f) := optimal.mpr le_rfl
  exact ⟨⟨_,ht,hb⟩,ht.joint hb⟩

theorem equivalence : TangentBound ↔ Literal := ⟨literal,extend ∘ restrict⟩

theorem zero_one : TangentBound ↔ ZeroOne := ⟨restrict ∘ literal,extend⟩

end LogRank.TangentAudit
