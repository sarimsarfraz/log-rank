module
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Algebra.Group.Subgroup.Finite

/-! Normal subgroups of finite powers of perfect simple groups. -/
@[expose] public section
noncomputable section
namespace LogRank.AltAut
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open Subgroup MulAction
open scoped Nat commutatorElement

variable {I A : Type} [Finite I] [Group A] [IsSimpleGroup A]


/-- A normal subgroup contains the full product of all the coordinates
on which it has nontrivial projection. -/
theorem normal_full (hp : _root_.commutator A = ⊤)
    (K : Subgroup (I → A)) [hK : K.Normal] (x : I → A)
    (h : ∀ i, (∀ y ∈ K, y i = 1) → x i = 1) : x ∈ K := by
  let L := fun i => K.map (Pi.evalMonoidHom (fun _ : I => A) i)
  have hh (i : I) : L i = ⊥ ∨ L i = ⊤ := by
    have : (L i).Normal :=
      hK.map _ (fun a => ⟨fun _ => a,rfl⟩)
    exact IsSimpleGroup.eq_bot_or_eq_top_of_normal _
  have hle : Subgroup.pi Set.univ L ≤ K := by
    rw [Subgroup.pi_le_iff]
    intro i
    rcases hh i with hi|hi
    · rw [hi,Subgroup.map_bot]
      exact bot_le
    rw [map_le_iff_le_comap,hi,← hp]
    refine commutator_le.mpr fun a _ b _ => ?_
    obtain ⟨z,hz,hza⟩ := mem_map.mp (show a ∈ L i by rw [hi]; exact mem_top _)
    change z i = a at hza
    let y : I → A := Pi.mulSingle i b
    have hc : ⁅z,y⁆ ∈ K := by
      rw [commutatorElement_def,mul_assoc,mul_assoc]
      exact K.mul_mem hz (by rw [← mul_assoc]; exact hK.conj_mem _ (K.inv_mem hz) y)
    change (Pi.mulSingle i ⁅a,b⁆ : I → A) ∈ K
    convert hc using 1
    ext j
    by_cases he : j = i
    · subst j
      simp [y,commutatorElement_def,hza]
    simp [y,commutatorElement_def,Pi.mulSingle_eq_of_ne he]
  apply hle
  refine (mem_pi _).mpr fun i _ => ?_
  rcases hh i with hi|hi
  · rw [hi,mem_bot]
    apply h i
    intro y hy
    have hm : y i ∈ L i := ⟨y,hy,rfl⟩
    rwa [hi,mem_bot] at hm
  rw [hi]
  exact mem_top _

end LogRank.AltAut
