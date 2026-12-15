module
public import LogRank.Chief.Profile
public import LogRank.Chief.Decompose
public import LogRank.Chief.Plan
public import LogRank.Sections.Product
public import LogRank.AltAut.Split

/-!
# Classifying a minimal normal layer

A bound on composition factors with an alternating exception suffices
to choose either a section-small quotient model, or a direct power of
a single alternating group in its standard model. We supply compatible
outer constraints on every alternating layer of degree at least seven.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G Q : Type} [Group G] [Group Q]

open Real Sections

variable {M N : Subgroup G} {B b : ℝ} {m q : ℕ}

/-- The form of the selected large layers. -/
def LargePower (Q : Type) [Group Q] (q : ℕ) : Prop :=
  ∃ m : ℕ, q < m ∧ 7 ≤ m ∧ ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I),
    Nonempty (Q ≃* (I → alternatingGroup (Fin m)))

/-- The quotient model carries its finite group structure. -/
structure Model (M N : Subgroup G) where
  Q : Type
  [groupQ : Group Q]
  [finiteQ : Finite Q]
  p : N →* Q
  factor : Factor M N p

attribute [instance] Model.groupQ Model.finiteQ

def Standard (Q : Type) [Group Q] (b : ℝ) : Prop :=
  Small Q b ∨ (LargePower Q 0 ∧ AdmitsOuter Q)

lemma log_card_perm (I : Type) [Finite I] :
    log (Nat.card (Equiv.Perm I) : ℝ) ≤ (Nat.card I : ℝ)^2 := by
  have hm := log_le_log (Nat.cast_pos.mpr (show 0 < Nat.card (Equiv.Perm I) from Nat.card_pos))
    (Nat.cast_le.mpr (show Nat.card (Equiv.Perm I) ≤ Nat.card I ^ Nat.card I from
      (Nat.card_perm (α := I)).trans_le (Nat.factorial_le_pow _)) : (_:ℝ) ≤ _)
  refine hm.trans ?_
  rw [Nat.cast_pow,log_pow,pow_two]
  exact mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma small_alt (hm : m ≤ q) (hb : (q:ℝ)^2 ≤ B) :
    Small (alternatingGroup (Fin m)) B := by
  apply Small.of_order
  have h := Nat.card_le_card_of_injective _ (alternatingGroup (Fin m)).subtype_injective
  refine (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr h)).trans
    ((log_card_perm (Fin m)).trans ?_)
  rw [Nat.card_fin]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) 2).trans hb

lemma Standard.control (h : Standard Q b) (h₁ : b ≤ B) (h₂ : (q:ℝ)^2 ≤ B) :
    Small Q B ∨ (LargePower Q q ∧ AdmitsOuter Q) := by
  rcases h with h|⟨⟨k,_,hk,I,hI,hI',⟨e⟩⟩,ho⟩
  · exact Or.inl (h.mono h₁)
  rcases le_or_gt k q with h|h
  · exact Or.inl ((Small.pi (fun _ : I => alternatingGroup (Fin k))
      (fun _ => small_alt h h₂)).of_injective e.toMonoidHom e.injective)
  exact Or.inr ⟨⟨k,h,hk,I,hI,hI',⟨e⟩⟩,ho⟩

lemma Factor.model [Finite G] {p : N →* Q} (h : Factor M N p) (hs : Standard Q b) :
    ∃ R : Model M N, Standard R.Q b := by
  let := Finite.of_surjective p h.onto
  exact ⟨{Q := Q, p := p, factor := h},hs⟩

lemma Interval.classify [Finite G] (h : Interval M N) (hp : Profile G b) :
    ∃ R : Model M N, Standard R.Q b := by
  rcases h.decompose with ⟨A,hA,hc,p,ha⟩|⟨S,hS,hSh,hsi,hn,I,hI,hI',p,hs⟩
  · exact ha.model (Or.inl Small.solvable)
  let i := Classical.choice hI'
  let π := Pi.evalMonoidHom (fun _ : I => S) i
  have hπ : Function.Surjective π := fun x => ⟨fun _ => x,rfl⟩
  rcases hp N h.upper.isSubnormal S hn (π.comp p) (hπ.comp hs.onto) with hsm|⟨k,hk,⟨e⟩⟩
  · exact hs.model (Or.inl (Small.pi (fun _ : I => S) (fun _ => hsm)))
  let R := I → alternatingGroup (Fin k)
  let E := MulEquiv.arrowCongr (Equiv.refl I) e
  have hk' : 7 ≤ Fintype.card (Fin k) := by simpa using hk
  refine (hs.change_model E).model (Or.inr ⟨?_,?_⟩)
  · exact ⟨k,by omega,hk,I,Fintype.ofFinite I,hI',⟨MulEquiv.refl R⟩⟩
  · exact ⟨AltAut.W (Fin k) I,AltAut.split hk',fun _ hw => AltAut.quotient hk' hw⟩

end LogRank.Chief
