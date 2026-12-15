module
public import LogRank.DyadicNoise.Raw
public import LogRank.DyadicNoise.Floor
public import LogRank.DyadicNoise.Trial

/-! Attainment at an interior point of the probability simplex. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p : Law G} {N T : ℕ} {ε : ℝ}

/-- The minimizer can be chosen strictly positive on the generated group.
Both time parameters are finite, and T may even be zero here. -/
theorem exists_minimum (hg : Generates p) (hn : 1 ≤ N) (he : 0 ≤ ε) :
    ∃ w, Minimum p w N T ε := by
  let B := potential p (uniform G) N T ε
  obtain ⟨δ,hd,hf⟩ := level_floor (T := T) hg hn he B
  let S := Set.Icc (fun _ : G => δ) (fun _ => (1:ℝ)) ∩ {x : G → ℝ | ∑ z, x z = 1}
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hi {w : Law G} (hw : w ∈ level p N T ε B) : w.mass ∈ S :=
    ⟨⟨hf w hw, w.le_one⟩, w.total⟩
  have hu : (uniform G).mass ∈ S :=
    hi ⟨fun z => by rw [uniform_apply]; positivity, le_rfl⟩
  have hcont : ContinuousOn (fun x => Raw.obj p x N T ε) S := by
    intro x hx
    let w : Law G := ⟨x, fun z => hd.le.trans (hx.1.1 z), hx.2⟩
    have hw : ∀ z, 0 < w z := fun z => hd.trans_le (hx.1.1 z)
    exact (Raw.cont_obj p N T ε hw).continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ⟨_, hu⟩ hcont
  let w : Law G := ⟨x, fun z => hd.le.trans (hx.1.1 z), hx.2⟩
  have hl (v : Law G) (hv : v.mass ∈ S) : potential p w N T ε ≤ potential p v N T ε := by
    rw [← Raw.obj_law, ← Raw.obj_law]
    exact hmin hv
  refine ⟨w, fun z => hd.trans_le (hx.1.1 z), ?_⟩
  intro v hv
  rcases le_total (potential p v N T ε) B with hb | hb
  · exact hl v (hi ⟨hv,hb⟩)
  · exact (hl _ hu).trans hb

end LogRank.Dyadic
