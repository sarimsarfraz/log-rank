module
public import LogRank.TangentFinish.Expansion

/-! Damping and the bound valid on the full support. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {G : Measurement Bool I} {z : ℂ} {x y : X}

lemma phase_keep (hz : z.re = 1) (c d : ℝ) :
    ‖phaseWeight z c (penalty d false)‖ = 1 := by
  rw [phase_norm hz]; simp [penalty]

lemma phase_drop (hz : z.re = 1) (c : ℝ) (hs : 0 < S) :
    ‖phaseWeight z c (penalty (log (S^p)) true)‖ = (S^p)⁻¹ := by
  rw [phase_norm hz]
  change exp (-log (S^p)) = _
  rw [exp_neg,exp_log (pow_pos hs p)]

lemma wave_size (hx : 0 < μ x) (hy : 0 < μ y) {P U : ℝ}
    (l : Outcome U) (b : Bool) (hg : Op (G.F b) 1) (hl : exp (score l) ≤ P) :
    cnorm (wave u m S p G z x y l b) ≤
      ‖phaseWeight z (score l) (penalty (log (S^p)) b)‖ * P := by
  rw [wave,cnorm_smul,cnorm_lift]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he := (component_op (u:=u) (m:=m) hy hg hl).apply (u.v x)
  rwa [norm_unit u x hx,mul_one] at he

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

lemma wave_true (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1)
    (hg : Op (G.F true) 1) (l : Outcome (bandWidth D S)) :
    cnorm (wave u m S p G z x y l true) ≤ 1 := by
  refine (wave_size hx hy l true hg (g.field l)).trans ?_
  rw [phase_drop hz _ g.pos,inv_mul_cancel₀ (pow_pos g.pos p).ne']

lemma wave_all (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1)
    (hg : ∀ i, Op (G.F i) 1) (l : Outcome (bandWidth D S)) (b : Bool) :
    cnorm (wave u m S p G z x y l b) ≤ S^p := by
  cases b
  · refine (wave_size hx hy l false (hg _) (g.field l)).trans ?_
    rw [phase_keep hz,one_mul]
  · exact (g.wave_true hx hy hz (hg _) l).trans (one_le_pow₀ g.one)

lemma rough (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1) (hg : ∀ i, Op (G.F i) 1) :
    cnorm (inserted u m D S p G z x y) ≤ 2*q^2 := by
  rw [← norm_repack,expansion]
  refine (cnorm_sum _ _).trans ?_
  refine (sum_le_sum fun l _ => (cnorm_sum _ _).trans
    (sum_le_sum fun b _ => g.wave_all hx hy hz hg l b)).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat]
  apply le_trans (b := q*(2*q))
  · have h := g.pos
    have hq := g.room.pos
    gcongr
    · exact g.levels_le.trans g.size
    · exact g.cap
  exact (by ring_nf; exact le_rfl)

end Budget
end LogRank.TangentArity.Cut
