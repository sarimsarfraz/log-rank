module

public import LogRank.ComponentTest.Fix

/-!
# Fixing all kernel types using the centralizer test
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G Q ι κ A : Type} [Group G] [Group Q]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {φ : G →* Q} {K : Subgroup G} {L : Subgroup Q} {U : URep G ι} {V : URep G κ}

/-- The test subgroup. -/
abbrev gate (φ : G →* Q) (L : Subgroup Q) : Subgroup G :=
  (centralizer (L : Set Q)).comap φ

lemma scalar_of_gate (hu : (U.restrict (gate φ L)).Scalar) : U.Scalar := by
  intro M hM
  rw [URep.mem_inter_iff] at hM
  exact hu _ (fun g => hM g)

attribute [-instance] MonoidHom.decidableMemKer

variable [Fintype G] [Fintype A] (P : Table φ.ker A)

lemma act_congr {x y : G} (hxy : φ x = φ y) (a : A) :
    act P x a = act P y a := by
  have hx : y⁻¹*x ∈ φ.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,hxy,inv_mul_cancel]
  have he : act P (y⁻¹*x) a = a := act_subgroup P ⟨_,hx⟩ a
  simpa only [← act_mul,mul_inv_cancel_left] using congrArg (act P y) he

lemma gate_commutes {g k : G} (hg : g ∈ L.comap φ) (hk : k ∈ gate φ L) (a : A) :
    act P g (act P k a) = act P k (act P g a) := by
  rw [← act_mul,← act_mul]
  exact act_congr P (by rw [map_mul,map_mul]; exact mem_centralizer_iff.mp hk _ hg) a

lemma ker_inertia (a : A) : φ.ker ≤ inertia (action P) a :=
  fun _ hg => act_subgroup P ⟨_,hg⟩ a

lemma inertia_index (hφ : Function.Surjective φ) (hu : U.Scalar)
    {a : A} (ha : a ∈ types P U) :
    ((inertia (action P) a).map φ).index ≤ Fintype.card ι := by
  rw [Subgroup.index_map,sup_eq_left.mpr (ker_inertia P a),MonoidHom.range_eq_top.mpr hφ,index_top,
    mul_one,(isotypic P U).index hu (by rw [isotypic_labels]; exact ha),isotypic_labels]
  exact types_card _ _

variable [Finite Q]

lemma fixes_some_type (hφ : Function.Surjective φ) (hu : U.Scalar)
    (hc : Sections.Commutes (Sections.orbit L))
    (hp : ∀ B ∈ Sections.orbit L, Sections.Component B)
    (hs : 4 * Real.log (Fintype.card ι : ℝ) < (Sections.orbit L).card)
    {a : A} (ha : a ∈ types P U) :
    ∃ b ∈ types P U, ∀ g ∈ L.comap φ, act P g b = b := by
  let S := inertia (action P) a
  have hex : ∃ B ∈ Sections.orbit L, ⁅B,B⁆ ≤ S.map φ := by
    by_contra! hn
    have hpos : 0 < ((S.map φ).index : ℝ) := Nat.cast_pos.mpr Subgroup.index_pos
    have hle := Real.log_le_log hpos (Nat.cast_le.mpr (inertia_index P hφ hu ha))
    exact hs.not_ge ((Sections.coset_bound hc hn).trans (by linarith only [hle]))
  obtain ⟨B,hB,hle⟩ := hex
  rw [(hp B hB).perfect] at hle
  obtain ⟨q,rfl⟩ := Sections.mem_orbit.mp hB
  obtain ⟨x,rfl⟩ := hφ q
  refine ⟨act P x⁻¹ a,(mem_types_act _ _ _ _).mpr ha,fun g hg => ?_⟩
  have hx : x*g*x⁻¹ ∈ S := by
    rw [← comap_map_eq_self (show φ.ker ≤ S from ker_inertia P a),Subgroup.mem_comap,
      map_mul,map_mul,map_inv]
    exact hle (show φ x * φ g * (φ x)⁻¹ ∈ Sections.turn (φ x) L from ⟨_,hg,rfl⟩)
  have he : act P (x*g*x⁻¹) a = a := hx
  rw [act_mul,act_mul] at he
  simpa only [act_inv] using congrArg (act P x⁻¹) he

/-- The centralizer acts transitively, so fixing one type forces every
preimage of the component to fix all the types. -/
theorem fixes_type (hφ : Function.Surjective φ) (hu : (U.restrict (gate φ L)).Scalar)
    (hc : Sections.Commutes (Sections.orbit L))
    (hp : ∀ B ∈ Sections.orbit L, Sections.Component B)
    (hs : 4 * Real.log (Fintype.card ι : ℝ) < (Sections.orbit L).card)
    {a : A} (ha : a ∈ types P U) {g : G} (hg : g ∈ L.comap φ) :
    act P g a = a := by
  obtain ⟨b,hb,hfix⟩ := fixes_some_type P hφ (scalar_of_gate hu) hc hp hs ha
  obtain ⟨k,hk,hkb⟩ := transitive P U (gate φ L) hu hb ha
  rw [← hkb,gate_commutes P hg hk,hfix g hg]

end LogRank.ComponentTest
