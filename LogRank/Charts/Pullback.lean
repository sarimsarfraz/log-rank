module
public import LogRank.Charts.Entries
public import LogRank.ProductSpec
public import LogRank.Trees

/-! Rank of a pair of parametrizations with independent translates. -/
@[expose] public section
noncomputable section
namespace LogRank.Charts
open Finset Matrix Module
open scoped Classical

variable {G H P X Y ι : Type} [Group G] [Group H] [Group P] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma Within.observe {W : Space G} {M : G → Matrix ι ι ℂ}
    (h : Within W M) {u : G → ℂ} (hu : u ∈ entries M) (a : G) :
    (fun x => u (a*x)) ∈ W := by
  induction hu using Submodule.span_induction with
  | mem _ hp =>
    rcases hp with ⟨p,rfl⟩
    exact h a p.1 p.2
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => exact Submodule.add_mem _ hi hj
  | smul r _ _ hi => exact Submodule.smul_mem _ r hi

def pull (f : P → Bool) (a : G → P) (b : H → P) (z : G × H) : Bool :=
  f (a z.1 * b z.2)

lemma private_protocol (f : P → Bool) {a : G → P} {b : H → P}
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (x : X → P) (y : Y → P) {k : ℕ}
    (h : Protocol (fun s t => pull f a b (s*t)) k) :
    Protocol (fun i j => f (x i * y j)) k := by
  choose u hu using ha
  choose v hv using hb
  simpa only [pull, Prod.fst_mul, Prod.snd_mul, mul_one, one_mul, hu, hv] using
    h.precomp (fun i => (u (x i),1)) (fun j => (1,v (y j)))

variable [Fintype G] [Fintype H]

/-- Neither of the two maps into P needs to respect multiplication.
The matrix on the left contains all translates on the full product group. -/
theorem pull_rank {f : P → Bool} {a : G → P} {b : H → P} {d e : ℕ}
    (ρ : P →* Matrix ι ι ℂ) (hf : (fun p => (sign (f p):ℂ)) ∈ entries ρ)
    (ha : Width (ρ ∘ a) d) (hb : Width (ρ ∘ b) e) :
    (productMatrix (pull f a b)).rank ≤ d*e := by
  obtain ⟨W,hw,hW⟩ := ha.mul hb
  have h := compose hf (fun z : G × H => a z.1 * b z.2)
  rw [show ((ρ : P → Matrix ι ι ℂ) ∘ fun z : G × H => a z.1 * b z.2) =
          (fun z => (ρ ∘ a) z.1 * (ρ ∘ b) z.2) by
        ext z i j; simp only [Function.comp_apply, map_mul]] at h
  exact (rank_le (M := productMatrix (pull f a b)) (fun x => hw.observe h x)).trans hW

end LogRank.Charts
