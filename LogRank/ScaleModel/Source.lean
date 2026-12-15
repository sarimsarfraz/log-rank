module
public import LogRank.ScaleModel.Scenario

/-! A common source for all fields and their future scalar tests. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer ScaleCuts ScaleAffine

variable {X Z U V H : Type} [Fintype X] [Fintype Z] [Fintype U] [Fintype V] [Fintype H]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε c d P S M : ℝ} {p : ℕ}

lemma Chart.Valid.raw {A : Chart X Z p} (h : A.Valid μ d P S M) :
    Op (canonical A.A) (P*S^p) := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  exact (h.caps x hx).raw

lemma Chart.Valid.shift {A : Chart X Z p} (h : A.Valid μ d P S M) (hn : Shift μ ν c) :
    A.Valid ν d P S M :=
  ⟨h.dim,h.unit.shift hn,fun x hx => h.caps x (hn.support hx),
    fun x hx => h.bounded x (hn.support hx)⟩

lemma Piece.Valid.raw {A : Piece X Z p} (h : A.Valid μ b) :
    Op (canonical A.A) (b.P*b.S^p) := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  exact (h.caps x hx).raw

lemma Piece.Valid.shift {A : Piece X Z p} (h : A.Valid μ b) (hn : Shift μ ν c) :
    A.Valid ν b :=
  ⟨h.low,h.high,h.unit.shift hn,h.last.shift hn,fun x hx => h.caps x (hn.support hx),
    fun x hx => h.eq x (hn.support hx),h.bound.shift hn⟩

lemma Scenario.Valid.shift (h : D.Valid μ) (hn : Shift μ ν c) : D.Valid ν :=
  ⟨h.count,h.output,h.input,h.chart.shift hn,fun i => (h.records i).shift hn,
    h.Y.shift hn,h.low.shift hn,h.residual.shift hn,h.fit.shift hn,
    h.combined.shift hn,h.actual.shift hn,h.baseValue.shift hn⟩

namespace ReplaceData

def length (b : ReplaceData) := (b.m+1)*(b.p+2)

lemma length_bound (b : ReplaceData) :
    b.m*(b.p+2) + b.length ≤ b.Q := by
  have h1 := Nat.mul_le_mul (by omega : b.m+1 ≤ b.m+b.p+2)
    (by omega : b.p+2 ≤ b.m+b.p+2)
  have h2 := Nat.pow_le_pow_right (by omega : 0 < b.m+b.p+2) (by decide : 2 ≤ 3)
  have h3 := Nat.mul_le_mul_right (b.p+2) (Nat.le_succ b.m)
  change b.m*(b.p+2) ≤ (b.m+1)*(b.p+2) at h3
  rw [sq] at h2
  unfold length Q
  omega

structure Source (b : ReplaceData) (μ : Law X) (G : ℝ) (g : X → U → ℝ) : Prop where
  unit : Bdd μ g 1
  const : ∀ {V : Type} [Fintype V] (y : V → ℝ), vnorm y ≤ 2 →
    Readable μ g (b.largeBase G) 1 1 (fun _ => y)
  regular : Scalar μ b.s.K b.rate₀ (fun x => power b.length (g x))

namespace Source
variable {g : X → U → ℝ} {v : X → V → ℝ} {w : X → H → ℝ} {a d e l : ℕ}

lemma one (h : b.Source μ G g) : Readable μ g (b.largeBase G) 1 1 (scalarOne X) :=
  h.const (fun _ : Unit => 1) (by norm_num [vnorm,dotProduct])

lemma observe (h : b.Source μ G g) (q : b.Checks G R τ δ κ ε)
    (hv : Readable μ g (b.largeBase G) a d v) (ha : a ≤ b.length) (hd : d ≤ b.m*(b.p+2)) :
    Observable μ (fun x => power b.length (g x)) R v := by
  obtain ⟨A,hA,he⟩ := hv.pad (q.G1.trans q.GY) h.one ha
  exact ⟨A,hA.mono ((pow_le_pow_right₀ (q.G1.trans q.GY)
    (le_trans (Nat.add_le_add_right hd _) b.length_bound)).trans q.hR),he⟩

lemma mixed (h : b.Source μ G g) (q : b.Checks G R τ δ κ ε)
    (hv : Readable μ g (b.largeBase G) a d v) (hw : Readable μ g (b.largeBase G) e l w)
    (ha : a ≤ b.length) (hd : d ≤ b.m*(b.p+2))
    (he : e ≤ b.length) (hl : l ≤ b.m*(b.p+2)) :
    Mixed μ b.s.K base v w :=
  (h.observe q hv ha hd).mixed (h.observe q hw he hl) h.regular q.R0 q.spare

lemma scalar (h : b.Source μ G g) (q : b.Checks G R τ δ κ ε)
    (hv : Readable μ g (b.largeBase G) a d v)
    (ha : a ≤ b.length) (hd : d ≤ b.m*(b.p+2)) :
    Scalar μ b.s.K base v := h.mixed q hv hv ha hd ha hd

lemma stable (h : b.Source μ G g) (q : b.Checks G R τ δ κ ε)
    (hv : Readable μ g (b.largeBase G) a d v) (hw : Readable μ g (b.largeBase G) e l w)
    (ha : a ≤ b.length) (hd : d ≤ b.m*(b.p+2))
    (he : e ≤ b.length) (hl : l ≤ b.m*(b.p+2))
    (hn : Shift μ ν (b.s.K^b.late)) {A : Matrix V H ℝ} (ha' : Op A 1) :
    |ν.E (fun x => v x ⬝ᵥ (A *ᵥ w x)) - μ.E (fun x => v x ⬝ᵥ (A *ᵥ w x))| ≤
      R*R*(2*κ) := by
  have h0 : b.gap ≤ b.rate₀ := by
    unfold rate₀
    linarith only [q.hrate,q.hgap']
  have h1 : b.late ≤ b.rate₀-b.gap := by
    unfold late rate₀
    linarith only [q.hgap]
  have hh := (h.observe q hv ha hd).stable (h.observe q hw he hl) h.regular
    (h.unit.power b.length) b.s.hk q.hgap h0 q.gap
    (hn.mono (Real.rpow_le_rpow_of_exponent_le b.s.hk' h1)) ha' q.R0
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q.shift
    (by norm_num)) (mul_self_nonneg _))

end Source
end ReplaceData
end LogRank.ScaleModel
