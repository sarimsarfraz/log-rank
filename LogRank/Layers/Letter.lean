module
public import LogRank.AltChart.Layer
public import LogRank.Chief.Cover

/-! One finite abelian source at each level of a normal series. -/
@[expose] public section
noncomputable section
namespace LogRank.Layers
open AltChart AltSlots GroupEntropy Interaction.Clifford Chief Charts Coordinate Finset
open scoped Classical Matrix

variable {G H Γ ι A : Type} [Group G] [Group H] [Group Γ]
  [Fintype G] [Fintype H] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype A]

variable {r : ℕ} {B b : ℝ} (R : Series G B)

/-- A letter is chosen in the constrained subgroup. Only a large level
needs to cover the quotient. At unselected levels the identity suffices. -/
structure Letter (r : ℕ) (i : Fin R.depth) where
  D : Type
  [commGroup : CommGroup D]
  [fintype : Fintype D]
  a : D → R.T i
  big : R.large i → Function.Surjective (R.φ i ∘ a)
  small : ¬ R.large i → ∃ t, a t = 1
  fits : Fits r ((R.N i).subgroupOf (R.N (i.val+1))) (Subgroup.inclusion (R.T_le i) ∘ a)

attribute [instance] Letter.commGroup Letter.fintype

lemma tiny (i : Fin R.depth) (hi : ¬ R.large i) : Nonempty (Letter R r i) := by
  exact ⟨⟨Unit,fun _ => 1,fun h => (hi h).elim,fun _ => ⟨(),rfl⟩,fits_const _⟩⟩

variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq α]

def proj (i : ℕ) (E : R.Q i ≃* Alt I α) : R.T i →* Alt I α :=
  E.toMonoidHom.comp (R.φ i)

omit [Fintype I] in
lemma proj_ker (i : ℕ) (E : R.Q i ≃* Alt I α) (x : R.T i) :
    proj R i E x = 1 ↔ (x:G) ∈ R.N i := by
  rw [← R.φ_ker]
  exact E.map_eq_one_iff

theorem large (i : Fin R.depth) (hi : R.large i) (E : R.Q i ≃* Alt I α)
    (hb : 0 ≤ b) (hc : cutoff r b ≤ (Fintype.card α:ℝ))
    (h : Invisible r ((R.N i).subgroupOf (R.N (i.val+1))) b
      (proj R i E) (Subgroup.inclusion (R.T_le i))) : Nonempty (Letter R r i) := by
  have hp : Function.Surjective (proj R i E) := E.surjective.comp (R.onto i)
  obtain ⟨D,_,_,a,ha,hf⟩ := layer hb hc hp (Subgroup.inclusion_injective (R.T_le i))
    (fun t ht => (proj_ker R i E t).mp ht) h
  refine ⟨⟨D,a,?_,fun hh => (hh hi).elim,hf⟩⟩
  intro _ q
  obtain ⟨z,hz⟩ := ha (E q)
  exact ⟨z,E.injective hz⟩

theorem protected_large (i : Fin R.depth) (hi : R.large i) (E : R.Q i ≃* Alt I α)
    (hb : 0 ≤ b) (hc : cutoff r b ≤ (Fintype.card α:ℝ))
    {b₀ : ℝ} (hn : RelativeNormalizer.Bound r b₀ b) (hg : Profile G b₀)
    (hp : R.Protected i b) : Nonempty (Letter R r i) := by
  apply large R i hi E hb hc
  intro A _ P u S h hd h5 hlog
  exact fixed_away R i P u S (proj R i E) (E.surjective.comp (R.onto i))
    (proj_ker R i E) h hn hg hp hd h5 hlog

end LogRank.Layers
