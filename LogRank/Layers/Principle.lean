module
public import LogRank.Layers.Simple
public import LogRank.Layers.Profile
public import LogRank.PermNormalizer
public import LogRank.LinearNormalizer.Primitive
public import LogRank.Imprimitive

/-! The group-theoretic reduction for a fixed degree. -/
@[expose] public section
noncomputable section
namespace LogRank.Layers
open AltChart AltSlots GroupEntropy Interaction.Clifford Chief Charts Coordinate Finset
open scoped Classical Matrix

variable {G H Γ ι A : Type} [Group G] [Group H] [Group Γ]
  [Fintype G] [Fintype H] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype A]

open LinearNormalizer
variable {r c : ℕ} {B : ℝ}

theorem normalizers (hd : Dichotomy r B) (hb : 1 ≤ B) :
    NormalizerBound r (primitiveBudget r B) :=
  Imprimitive.quotient (primitive_bound hd hb) (PermNormalizer.quotient hd hb)

theorem profiles (hd : Dichotomy r B) (hb : 1 ≤ B) :
    Imprimitive.ProfileBound r (primitiveBudget r B) :=
  Imprimitive.profile (primitive_profile hd hb) (PermNormalizer.profile hd hb)

/-- A size dichotomy up to degree r² suffices at degree r. -/
theorem principle [Nonempty ι] (hd : Dichotomy r B) (hb : 1 ≤ B)
    (U : URep G ι) (hi : Function.Injective U.mat) (hr : Fintype.card ι ≤ r) :
    Parametrized U ((cutoff r (primitiveBudget r B))^2) :=
  from_profile (profiles hd hb G ι U hi hr) (budget_nonneg r (zero_le_one.trans hb))
    le_rfl (fun D δ _ _ _ _ _ V hv hv' T _ ht _ =>
      normalizers hd hb D δ V hv hv' T ht) U hr

omit [Fintype G] in
lemma Parametrized.mono {U : URep G ι} (h : Parametrized U B)
    {B' : ℝ} (hb : B ≤ B') : Parametrized U B' := by
  obtain ⟨Λ,_,_,a,ha,hs,hw⟩ := h
  exact ⟨Λ,inferInstance,inferInstance,a,ha,hs.mono hb,hw⟩

theorem charts [Nonempty ι] (U : URep G ι) (hi : Function.Injective U.mat)
    (hd : Dichotomy (Fintype.card ι) ((L (Fintype.card ι))^c)) :
    Parametrized U ((L (Fintype.card ι))^(exponent c)) := by
  have hr := Fintype.card_pos (α := ι)
  have hb := one_le_pow₀ (one hr) (n := c)
  exact (principle hd hb U hi le_rfl).mono (cover_budget hr (zero_le_one.trans hb) le_rfl)

end LogRank.Layers
