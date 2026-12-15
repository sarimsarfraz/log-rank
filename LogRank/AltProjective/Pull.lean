module

public import LogRank.AltProjective.Small

/-!
# Pullbacks of central extensions
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

open GroupEntropy Interaction.Clifford Sections
open Real (log log_le_log)
open scoped Matrix

variable {E A ι : Type} [Group E] [Group A] [Fintype ι] [DecidableEq ι]
  {π : E →* A} {U : URep E ι}

variable {T : Type} [Group T] (π : E →* A) (φ : T →* A)

/-- The pullback keeps the second map arbitrary. In particular, the small
alternating-group homomorphism into the target need not be injective. -/
def fibre : Subgroup (E × T) :=
  (π.comp (MonoidHom.fst E T)).eqLocus (φ.comp (MonoidHom.snd E T))

def first : fibre π φ →* E := (MonoidHom.fst E T).comp (fibre π φ).subtype
def second : fibre π φ →* T := (MonoidHom.snd E T).comp (fibre π φ).subtype

lemma compatible_fibre (x : fibre π φ) : π (first π φ x) = φ (second π φ x) := x.property

def action (U : URep E ι) (φ : T →* E) : URep T ι where
  mat := U.mat.comp φ
  inv g := by rw [MonoidHom.comp_apply,MonoidHom.comp_apply,map_inv,U.inv]

variable {π}

lemma Cover.fibre (c : Cover π) : Cover (second π φ) := by
  constructor
  · intro x
    obtain ⟨e,he⟩ := c.onto (φ x)
    exact ⟨⟨(e,x),he⟩,rfl⟩
  intro x hx
  have h₂ : second π φ x = 1 := MonoidHom.mem_ker.mp hx
  have h₁ : π (first π φ x) = 1 := by rw [compatible_fibre,h₂,map_one]
  refine mem_center_iff.mpr fun y => Subtype.ext (Prod.ext ?_ ?_)
  · exact mem_center_iff.mp (c.central (MonoidHom.mem_ker.mpr h₁)) (first π φ y)
  · change second π φ y * second π φ x = second π φ x * second π φ y
    rw [h₂,mul_one,one_mul]

lemma Detects.fibre (h : Detects π U) : Detects (second π φ) (action U (first π φ)) := by
  intro x hx hne
  apply h (first π φ x)
  · rw [compatible_fibre,hx,map_one]
  · exact fun he => hne (Subtype.ext (Prod.ext he hx))

lemma first_derived :
    (derived (second π φ) ⊤).map (first π φ) ≤ derived π φ.range := by
  have h : ((⊤ : Subgroup T).comap (second π φ)).map (first π φ) ≤ φ.range.comap π := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨second π φ x,(compatible_fibre π φ x).symm⟩
  rw [derived,map_commutator]
  exact commutator_mono h h

/-- Lift an alternating-group homomorphism through a detected central extension. -/
theorem Cover.over_alt {α : Type} [Fintype α] [DecidableEq α] [Fintype E] [Nonempty ι]
    (c : Cover π) (h : Detects π U) (φ : alternatingGroup α →* A)
    (hs : 10 + 40 * log (Fintype.card ι:ℝ) ≤ Fintype.card α) :
    ∃ F : alternatingGroup α →* E,
      (∀ x, π (F x) = φ x) ∧ ∀ x, F x ∈ derived π φ.range := by
  obtain ⟨F,hF,hd⟩ := (c.fibre φ).split_alt (h.fibre φ) hs
  refine ⟨(first π φ).comp F,fun x => ?_,fun x => first_derived φ (Subgroup.mem_map_of_mem _ (hd x))⟩
  rw [MonoidHom.comp_apply,compatible_fibre,hF]

end LogRank.AltProjective
