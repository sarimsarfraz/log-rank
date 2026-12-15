module
public import LogRank.TangentArity.Clipping

/-! The corrected entropy derivative before changing the mark. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks SongZhang SongZhang.Gram Matrix Finset Real CubePower
open PowersBlocks.Second
open scoped Classical Matrix

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
  (a : Signal μ ι) (b : Signal μ κ)

omit [DecidableEq ι] [DecidableEq κ] in
theorem second_marginal : (a.prod b).ensemble.state.marginal = b.ensemble.state := by
  apply State.ext
  ext i j
  change (∑ k, (a.prod b).ensemble.state.A (k,i) (k,j)) = _
  simp only [TangentStates.signal_entry,← Law.E_sum]
  refine μ.E_congr fun x hx => ?_
  change ∑ k, a.v x k*b.v x i * (a.v x k*b.v x j) = b.v x i*b.v x j
  calc
    _ = (a.v x ⬝ᵥ a.v x) * (b.v x i*b.v x j) := by
      rw [dotProduct,Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [a.unit x hx,one_mul]

lemma slack_eq : slack (a.prod b).ensemble.state =
    log (Fintype.card ι : ℝ) - a.H + a.II b := by
  rw [slack,second_marginal,Signal.II]
  unfold Signal.H
  ring

lemma iso_entropy (hi : a.ensemble.Isotropic 2) :
    log (Fintype.card ι : ℝ) - a.H ≤ 1 := by
  let R := a.ensemble.state
  have hd : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (dimension R)
  have h₀ (i : ι) : R.eigen i ≤ 2/Fintype.card ι := by
    have h := a.ensemble.iso_quad hi (R.U.col i)
    have hu : R.U.col i ⬝ᵥ R.U.col i = 1 := by
      rw [← gram_dot,R.U_left,Matrix.one_apply_eq]
    rw [R.quad_eigen,hu,mul_one] at h
    exact h
  have he : R.spectrum.E (fun i => log (R.spectrum i)) ≤ log 2 - log (Fintype.card ι:ℝ) := by
    rw [← log_div (by norm_num) hd.ne']
    exact R.spectrum.E_le_of_forall_le fun i h => log_le_log h (h₀ i)
  change log (Fintype.card ι:ℝ) - R.H ≤ 1
  rw [State.H_spectrum,Law.H]
  linarith only [he,TangentStates.two_log.2]

def bandWidth (D S : ℝ) := 8*(2 + 2* TangentStates.exponent D * log S)
def meanLimit (D S : ℝ) := 11 + 20*TangentStates.exponent D * log S

variable {a} {D S k : ℝ} {m : ℕ}

theorem Scope.price (h : Scope a D k S) (hm : (m:ℝ)+1 ≤ S) (hi : a.ensemble.Isotropic 2) :
    let R := (a.prod (a.copies m)).ensemble.state
    a.II (a.copies m) ≤ ((meter R (bandWidth D S)).law R).E score +
        log (2*(meanLimit D S+1)) + 6 := by
  intro R
  have hs := h.scale
  have he := exponent_ge h.dimension
  have hs' : 0 < S := by linarith
  have hl : 0 < meanLimit D S := by
    unfold meanLimit
    have hv := log_scale hs
    positivity
  have ha : slack R + 10 ≤ meanLimit D S := by
    unfold R meanLimit
    rw [slack_eq]
    linarith only [iso_entropy a hi,h.information hm]
  have hh : a.II (a.copies m) ≤ slack R := by
    unfold R
    rw [slack_eq]
    linarith only [a.H_le]
  refine hh.trans (clipped_slack R hl ha hs' h.logdim ?_)
  refine le_trans (h.rarity hm _ ((meter R (bandWidth D S)).contractive (upper _))
    (top_reference a _ hi (by unfold bulk; positivity) ?_)) (bulk_cut hs h.dimension)
  rw [log_mul (by norm_num) (by unfold bulk; positivity),bulk,log_rpow hs',bandWidth]
  linarith only [TangentStates.two_log.2]

end LogRank.TangentArity

