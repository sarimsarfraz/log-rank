module
public import LogRank.Layers.Prefix
public import LogRank.Sections.Product

/-! Polynomial width for a representative map on the whole group. -/
@[expose] public section
noncomputable section
namespace LogRank.Layers
open AltChart AltSlots GroupEntropy Interaction.Clifford Chief Charts Coordinate Finset
open scoped Classical Matrix

variable {G H Γ ι A : Type} [Group G] [Group H] [Group Γ]
  [Fintype G] [Fintype H] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype A]

variable {r : ℕ} {B : ℝ} {R : Series G B} (D : ∀ i, Letter R r i)

omit [Fintype G] in
lemma entries_width (U : URep G ι) : Width U.mat (Fintype.card ι ^ 2) := by
  refine ⟨entries U.mat,?_,by rw [sq]; exact entries_dim _⟩
  intro g i j
  simp_rw [map_mul]
  have he : (fun x => (U.mat g * U.mat x) i j) =
      ∑ k, U.mat g i k • (fun x => U.mat x k j) := by
    ext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (entry U.mat k j)

/-- The complement contributes a single factor of degree squared.
All the other layers together cost degree to the power 40963. -/
theorem total (U : URep G ι) (hr : Fintype.card ι ≤ r) :
    Width (fun z => U.mat (R.evaluation (images D) z)) ((Fintype.card ι)^(2+(40962+1))) := by
  have hw := (prefix_cost D _ le_rfl).finish U hr
  have hc := (entries_width U).precomp R.C.subtype
  rw [pow_add]
  have he : (fun z => U.mat (R.evaluation (images D) z)) =
      (fun z : R.C × Source D => U.mat (z.1 : G) * U.mat (partialWord D R.depth z.2 : G)) :=
    funext fun _ => map_mul _ _ _
  rw [he]
  exact hc.mul hw

def Parametrized (U : URep G ι) (B : ℝ) : Prop :=
  ∃ (Λ : Type) (_ : Group Λ) (_ : Fintype Λ) (a : Λ → G), Function.Surjective a ∧
    Sections.Small Λ B ∧ Width (fun x => U.mat (a x)) ((Fintype.card ι)^(2+(40962+1)))

include D in
theorem combine (U : URep G ι) (hr : Fintype.card ι ≤ r) : Parametrized U B := by
  refine ⟨R.C × Source D,inferInstance,inferInstance,R.evaluation (images D),
    covers D,?_,total D U hr⟩
  exact R.small_C.prod Sections.Small.solvable

/-- A normal series suffices if each selected layer has an alternating
quotient of large enough degree, with the lower factors protected. -/
theorem series (R : Series G B) {b : ℝ} (hb : 0 ≤ b)
    {b₀ : ℝ} (hn : RelativeNormalizer.Bound r b₀ b) (hg : Profile G b₀)
    (hl : ∀ i < R.depth, R.large i → R.Protected i b ∧
      ∃ m : ℕ, cutoff r b ≤ (m:ℝ) ∧ ∃ (I : Type) (_ : Fintype I),
        Nonempty (R.Q i ≃* Alt I (Fin m)))
    (U : URep G ι) (hr : Fintype.card ι ≤ r) : Parametrized U B := by
  have h (i : Fin R.depth) : Nonempty (Letter R r i) := by
    by_cases hi : R.large i
    · obtain ⟨hp,m,hm,I,_,⟨E⟩⟩ := hl i i.isLt hi
      exact protected_large R i hi E hb (by rw [Fintype.card_fin]; exact hm) hn hg hp
    exact tiny R i hi
  exact combine (fun i => Classical.choice (h i)) U hr

end LogRank.Layers
