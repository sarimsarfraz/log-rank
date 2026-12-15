module
public import LogRank.PowersBlocks.Lift

/-! Measurement of the coarse spectrum on all but the first register. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law
namespace Second

abbrev Bin (κ : Type) [Fintype κ] := Bucket (Fintype.card κ)

variable (ξ : State κ)

include ξ in
lemma dimension : 0 < Fintype.card κ :=
  ξ.rank_pos.trans_le (rank_le_card_height _)

def code (i : κ) := index (Fintype.card κ) (ξ.eigen i)

def slices : Measurement (Bin κ) κ := (Spectrum.ofState ξ).measure (code ξ)

lemma masses : (slices ξ).law ξ = ξ.spectrum.push (code ξ) := by
  apply Law.ext
  intro j
  change ((Spectrum.ofState ξ).band (code ξ) j * ξ.A).trace = _
  rw [← Spectrum.ofState_mat ξ,Spectrum.trace_band,push_apply,Law.E]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : code ξ i = j <;> simp [hi,Spectrum.ofState,State.spectrum]

lemma slices_bound (j : Bin κ) (v : κ → ℝ) :
    quad ξ.A ((slices ξ).F j *ᵥ v) ≤ height j * quad ((slices ξ).F j) v := by
  rw [← Spectrum.ofState_mat ξ]
  refine (Spectrum.ofState ξ).band_sandwich (code ξ) j v fun i hi => ?_
  rw [← hi]
  exact le_height (dimension ξ) (ξ.eigen_nonneg _) (ξ.spectrum.le_one _)

variable (ρ : State (ι × κ))

def test := lift (slices ρ.marginal) ι

def p := Compression.law ρ (test ρ)

lemma first_law : (p ρ).push Prod.fst = ρ.marginal.spectrum.push (code ρ.marginal) :=
  (push ρ (slices ρ.marginal)).trans (masses _)

lemma trace_le (j : Bin κ) (v : κ → ℝ) :
    quad (ptr (Compression.block ρ (test ρ) j)) v ≤
      height j * quad ((slices ρ.marginal).F j) v := by
  rw [test,ptr_quad]
  exact slices_bound _ _ _

lemma p_le (z : Bin κ × (ι × κ)) : p ρ z ≤ Fintype.card ι * height z.1 := by
  have hh := height_pos (dimension ρ.marginal) z.1
  refine (Compression.spec ρ (test ρ) z.1).v_le hh.le (fun x => ?_) z.2
  rw [Compression.spec_mat]
  exact (trace_le ρ z.1 x).trans
    (mul_le_mul_of_nonneg_left (((slices ρ.marginal).contractive _).le x) hh.le)

lemma entropy_le :
    ρ.marginal.H ≤ -(p ρ).E (fun z => log (height z.1)) + 2 := by
  have h := congrArg (fun q : Law (Bin κ) => q.E fun j => log (height j)) (first_law ρ)
  rw [E_push,E_push] at h
  rw [h]
  exact entropy_buckets ρ.marginal.spectrum

end Second
end LogRank.PowersBlocks
