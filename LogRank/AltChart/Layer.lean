module
public import LogRank.AltChart.Fits
public import LogRank.AltChart.Selection
public import LogRank.AltChart.Product
public import LogRank.AltSlots.Away

/-! Low-dimensional representatives of an alternating layer, uniformly in the constituent. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open Charts GroupEntropy Interaction.Clifford AltSlots Real

variable [Fintype I] [Finite T] [Fintype H] {B B' : ℝ} {r : ℕ}
  {N : Subgroup H} [N.Normal] {p : T →* Alt I α} {k : T →* H}

/-- Only the unmarked alternating subgroups whose action preserves
the lower type need to act trivially on that type. -/
def Invisible (r : ℕ) (N : Subgroup H) [N.Normal] (B' : ℝ)
    (p : T →* Alt I α) (k : T →* H) : Prop :=
  ∀ (A : Type) [Fintype A] (P : Table N A) (u : A) (S : Marks I α),
    (away p S).map k ≤ inertia (action P) u → P.dim u ≤ r →
    (∀ i, 5 ≤ (S i)ᶜ.card) →
    (∀ i, B' < log (Nat.card (alternatingGroup ↥((S i)ᶜ)) : ℝ)) →
    Fixed P u ((away p S).map k)

theorem layer (hB : 0 ≤ B') (hc : cutoff r B' ≤ (Fintype.card α:ℝ))
    (hp : Function.Surjective p) (hk : Function.Injective k)
    (hker : ∀ t, p t = 1 → k t ∈ N) (hi : Invisible r N B' p k) :
    ∃ (Γ : Type) (_ : CommGroup Γ) (_ : Fintype Γ) (a : Γ → T),
      Function.Surjective (p ∘ a) ∧ Fits r N (k ∘ a) := by
  have hm : 5 ≤ Fintype.card α := by
    have h : (5:ℝ) ≤ Fintype.card α := le_trans (by norm_num) ((cutoff_large hB).trans hc)
    exact_mod_cast h
  obtain ⟨Γ,_,_,a,ha,ht⟩ := product hp hm
  refine ⟨Γ,inferInstance,inferInstance,a,ha,?_⟩
  intro ι A _ _ _ U hU hd P u hu C j
  have he : (inertia (action P) u).index = (types P U).card := by
    have hu' : u ∈ (isotypic P U).labels := by rwa [isotypic_labels]
    exact ((isotypic P U).index hU hu').trans (congrArg Finset.card (isotypic_labels P U))
  have hr := he.le.trans ((types_card P U).trans hd)
  obtain ⟨S,hs,h5,hsize,hfix⟩ := select hp (inertia (action P) u)
    (k := k) (fun t ht => le_inertia P u (hker t ht)) hr hB hc
  have hf := hi A P u S hfix ((type_dim_le P U hu).trans hd) h5 fun i =>
    cutoff_order hB hc (by rw [Fintype.card_coe]; exact hsize i)
      (by rw [Fintype.card_coe]; exact h5 i)
  have hb : P.multiplicity (U.restrict N) u ≤ r := by
    have ht' := card_pos.mpr ⟨u,hu⟩
    exact (Nat.le_mul_of_pos_left _ ht').trans ((Nat.le_mul_of_pos_right _ (P.pos u)).trans
      ((ratio hU hu).le.trans hd))
  rw [he] at hs
  exact rectangular C (card_pos.mpr ⟨u,hu⟩) (by omega) hk hp hker hu hf hs ht
    ((cutoff_bound hB ((mem_types P U u).mp hu) hb).trans hc) hsize j

end LogRank.AltChart
