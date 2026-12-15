module

public import LogRank.ScaleIteration.Stacks
public import LogRank.ScaleIteration.Degree

/-!
# Building the initial pair of compressed expressions for a pass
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

def width (b : Pass) (k : ℕ) := (b.tier k).W * b.s.T^b.mid
def lastWidth (b : Pass) (k : ℕ) := (b.tier k).W * b.s.T^k

structure State (b : Pass) {X : Type} [Fintype X] {F : Collection X} (μ : Law X) (k : ℕ)
    (T : Tape X F.Z b.p) (f : X → F.Z → ℝ) : Prop where
  valid : F.Valid μ b.s.T b.n b.W
  count : Fintype.card T.D + k ≤ b.n
  last : ∀ i, (Fintype.card (T.entry i).H:ℝ) ≤ b.z
  recorded : ∀ i, (T.entry i).Valid μ (width b k) (b.tier k).P (b.tier k).S b.s.bound
  retained : Expressed μ b.p (F.retained b.mid b.W) (width b k) 1 (b.tier k).P (b.tier k).S
  high : Expressed μ b.p f (width b k) (lastWidth b k) (b.tier k).P (b.tier k).S
  bound : Bdd μ f (b.tier k).B

lemma output_size (h : b.Ready replacementCheck) (hv : F.Valid μ b.s.T b.n b.W) :
    (Fintype.card F.Z:ℝ) ≤ b.z := by
  have hw : 1 ≤ b.W := (by norm_num : (1:ℝ) ≤ 2).trans b.hw
  refine (output_card hv hw b.s.ht).trans ?_
  rw [Pass.z,pow_succ']
  exact mul_le_mul_of_nonneg_right h.stack (pow_nonneg (zero_le_one.trans b.s.ht) _)

lemma retained_size (h : b.Ready replacementCheck) (hv : F.Valid μ b.s.T b.n b.W) :
    (Fintype.card (Low F b.mid):ℝ)+1 ≤ width b b.n := by
  have hw : 1 ≤ b.W := (by norm_num : (1:ℝ) ≤ 2).trans b.hw
  have ht : 1 ≤ b.s.T^b.mid := one_le_pow₀ b.s.ht
  have hr : 1 ≤ b.W * b.W * b.s.T^b.mid :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hw hw) ht
  have hs := mul_le_mul_of_nonneg_right h.low (zero_le_one.trans ht)
  rw [width]
  linarith only [low_card hv hw b.s.ht b.mid,hr,hs]

lemma retained_start (h : b.Ready replacementCheck) (hv : F.Valid μ b.s.T b.n b.W) :
    Expressed μ b.p (F.retained b.mid b.W) (width b b.n) 1 (b.tier b.n).P (b.tier b.n).S := by
  have hw : 1 ≤ b.W := (by norm_num : (1:ℝ) ≤ 2).trans b.hw
  let e := includeLow (F := F) b.mid
  let u := fun x => (push e)ᵀ *ᵥ F.retained b.mid b.W x
  have hs : Small (push e) := push_small (includeLow_inj b.mid)
  have hu : Bdd μ u 1 := fun x hx =>
    (vnorm_small hs.transpose _).trans (retained_unit hv hw b.mid x hx)
  have hp : 1 ≤ b.p := by
    have hn := b.hn
    unfold Pass.p arity
    have ht : 0 < b.n + b.m := by omega
    change 0 < 100*(b.n+b.m)^2
    positivity
  exact ((in_power hu (retained_size h hv) hp h.baseP (b.tier b.n).hS).contract hs).congr
    fun x _ => (retained_pull F b.mid b.W x).symm

def emptyTape (X Z : Type) (p : ℕ) : Tape X Z p :=
  ⟨Empty,inferInstance,fun i => i.elim⟩

lemma start (h : b.Ready replacementCheck) (hv : F.Valid μ b.s.T b.n b.W) :
    State (F := F) b μ b.n (emptyTape X F.Z b.p) (F.high b.mid b.W) := by
  have hw : 1 ≤ b.W := (by norm_num : (1:ℝ) ≤ 2).trans b.hw
  have hf := high_unit hv hw b.mid
  refine ⟨hv,by change Fintype.card Empty + b.n ≤ b.n; rw [Fintype.card_empty,zero_add],fun i => Empty.elim i,fun i => Empty.elim i,
    retained_start h hv,in_last hf ?_ ?_ h.baseP (b.tier b.n).hS,
    hf.mono (b.tier b.n).hB⟩
  · exact one_le_mul_of_one_le_of_one_le (b.tier b.n).hW (one_le_pow₀ b.s.ht)
  have ht : 0 ≤ b.s.T^b.n := pow_nonneg (zero_le_one.trans b.s.ht) _
  exact (output_card hv hw b.s.ht).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.low,sq_nonneg b.W]) ht)

end LogRank.ScaleIteration
