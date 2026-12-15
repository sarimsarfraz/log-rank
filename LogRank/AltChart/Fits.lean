module
public import LogRank.AltChart.Rectangular
public import LogRank.AltSlots.Copies

/-! A common dimension budget for each restricted representation at one layer. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open Charts GroupEntropy Interaction.Clifford AltSlots Matrix
open scoped Matrix

variable [Fintype H] [Fintype G] {r : ℕ}
  {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
  {N : Subgroup H} {P : Table N A} {U : URep H ι} {u : A}

lemma ratio [N.Normal] (hU : U.Scalar) (hu : u ∈ types P U) :
    (types P U).card * P.multiplicity (U.restrict N) u * P.dim u = Fintype.card ι := by
  have ha : u ∈ (isotypic P U).labels := by rwa [isotypic_labels]
  have hd := (isotypic P U).degree hU ha
  rw [(isotypic P U).index hU ha,isotypic_labels,isotypic_dim,mul_comm (P.dim u),
    ← mul_assoc] at hd
  exact hd

omit [Fintype ι] [DecidableEq ι] in
lemma width_const {κ : Type} (M : Matrix ι κ ℂ) : Width (fun _ : G => M) 1 := by
  exact (Reads.const (G := G) (M := 1) (d := 0) M).width le_rfl id

/-- The allowed factor is the degree ratio raised to a fixed power.
The parameter map is independent of the representation, the constituent
and the choice of each embedded copy. -/
def Fits (r : ℕ) (N : Subgroup H) (d : G → H) : Prop :=
  ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [Fintype A]
    (U : URep H ι) (_ : U.Scalar) (_ : Fintype.card ι ≤ r)
    (P : Table N A) (u : A) (_ : u ∈ types P U) (C : Copies P U u)
    (j : Fin (P.multiplicity (U.restrict N) u)),
    Width (fun x => U.mat (d x) * C.J j)
      (((types P U).card * P.multiplicity (U.restrict N) u)^40962)

lemma ratio_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : 1 ≤ (a*b)^n :=
  Nat.one_le_pow _ _ (Nat.mul_pos ha hb)

lemma fits_const (v : H) : Fits r N (fun _ : G => v) := by
  intro ι A _ _ _ U _ _ P u hu C j
  have he := card_pos.mpr ⟨u,hu⟩
  have hb := (mem_types P U u).mp hu
  refine width_mono (width_const (U.mat v * C.J j)) ?_
  exact ratio_pos he hb 40962

end LogRank.AltChart
