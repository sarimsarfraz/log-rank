module
public import LogRank.TangentArity.Bounds
public import LogRank.TangentArity.Component

/-!
# A single likelihood level and a single set of output slots

The required correction is presented as a quadratic bound on the mark.
It is independent of the random companion label.
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second
open ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
  {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}
  {l : Outcome (bandWidth D S)} {s : Finset (Option (Fin m))}

lemma pair_tail (h : Room k q) {a : ℝ} (ha : a ≤ exp (-(q^80000))) :
    a + exp (-(k^(1/8:ℝ))) ≤ exp (-(q^11999)) := by
  exact (add_le_add (ha.trans (exp_le_exp.mpr (neg_le_neg
    (h.mono (by decide : 12000 ≤ 80000))))) (h.tiny le_rfl)).trans (h.pair _)

set_option maxHeartbeats 800000 in
theorem one_cut (g : Budget I m n p A m₀ S k q C D Z L Lr)
    (hop : Operator C L) (hm : Multi C L) (hreg : Regularization Lr)
    (hu : u.ensemble.Isotropic 2) (hc : Scalar μ k 1 u.v)
    (ha : Scalar μ k 1 (u.copies m).v)
    (hl : l ≠ 0) (hs : 1 ≤ s.card) (ht : s.card ≤ 2*p) :
    ∃ H : Mat I, H.PosSemidef ∧ H.trace ≤ Fintype.card I * S^(4*s.card) ∧
      ∀ M : Mat I, Op M 1 → Dom (Mᵀ*H*M) (S^(10*s.card) • (1:Mat I)) →
        Usual μ q 11997 (fun x => Fits (component u m l x M) S p s) := by
  obtain ⟨b,c,t,r,N,E,V,R,ε,U,w,h₁,h₂,h₃,hb,hc',ht',h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ :=
    g.cuts s.card hs ht (Words I s) (word_card _)
  let T := program u s l
  let a := u.copies m
  let d := (Fintype.card I:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (dimension u.ensemble.state)
  have hT : Op T (S^p) := program_op u s (g.field l)
  have hr : RowCap T r := program_row u (g.field l) h₅
  have hco : Coarse a T b (accuracy S p) := coarse h₁ hm hc hu (g.field l) h₂ h₃
  obtain ⟨J,hJ,hw⟩ := cut h₆ hb hc' h₄ hreg ha hT hr hco
  let B := restore d (project J T)
  have hop' : Op B U := hJ.restore hT ht' hd.le h₁₁.scale.le h₁₀
  have hh : (baseline a B).trace ≤ d*S^(4*s.card) := by
    rw [show B = restore d (project J T) from rfl,restore_cost _ hd.le]
    exact mul_le_mul_of_nonneg_left ((program_energy hu hl hJ h₈ hop hc).trans h₉) hd.le
  refine ⟨baseline a B,baseline_psd _ _,hh,fun M hM hH => ?_⟩
  have hp : Usual μ q 11999 (fun x => Op (block T (a.v x) -
      block (project J T) (a.v x)) (2*accuracy S p)) :=
    hw.trans (pair_tail g.room (g.small_tail (pow_pos g.pos _) g.cap))
  have hg : Usual μ q 11999 (fun x =>
      hs2 (gram B (a.v x) - baseline a B) ≤ d*(accuracy S p)^4) := by
    simp only [Usual,not_le]
    exact (gram_error h₁₁ ha hop' hd).trans ((g.room.tiny (by norm_num :
      (1/8:ℝ) ≤ 1/2)).trans (exp_le_exp.mpr (neg_le_neg (g.room.mono (by decide)))))
  have hf : Usual μ q 11999 (fun x => s.card = 1 → Op (block T (a.v x)) 3) := by
    by_cases he : s.card = 1
    · refine Usual.mono (P:=fun x => Op (block T (a.v x)) 3) ?_ (fun _ _ h _ => h)
      exact (first_limit h₆ g.room hreg hc' g.cap (h₇ he) g.small ha hT hr
        (program_flat hu hl he)).trans (pair_tail g.room le_rfl)
    exact Usual.everywhere fun _ _ h => (he h).elim
  refine ((hp.and hg g.room).and (hf.weaken g.room (by decide)) g.room).mono ?_
  intro x _ hx
  rw [Fits,component_cutMatrix]
  have he : 2 ≤ S^(10*s.card) := (by linarith only [g.base] : 2 ≤ S).trans
    (le_self_pow₀ g.one (by omega))
  refine ⟨approximate hx.1.1 hx.1.2 hM hH (by linarith) (by linarith) ?_,
    fun h => linear_bound (hx.2 h) hM⟩
  nlinarith only [mul_le_mul_of_nonneg_right he (by linarith only [he] : 0 ≤ S^(10*s.card))]

end LogRank.TangentArity.Cut
