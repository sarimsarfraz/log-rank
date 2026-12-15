module
public import LogRank.Chief.Interval

/-!
# Quotient models for a minimal normal layer

The conjugate projection kernels have intersection exactly the lower
term. In the nonabelian case, after retaining each distinct kernel
once, the simple projections are jointly surjective.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G Q : Type} [Group G] [Group Q]


namespace Factor
variable {N : Subgroup G} {p : N →* Q}

lemma equiv_bot (h : Factor ⊥ N p) : Function.Bijective p := by
  refine ⟨(MonoidHom.ker_eq_bot_iff p).mp (bot_unique ?_),h.onto⟩
  exact fun x hx => Subtype.ext ((h.ker x).mp hx)

lemma change_model {M : Subgroup G} {R : Type} [Group R]
    (h : Factor M N p) (e : Q ≃* R) : Factor M N (e.toMonoidHom.comp p) := by
  refine ⟨h.le,h.lower,h.upper,e.surjective.comp h.onto,fun x => ?_⟩
  exact (map_eq_one_iff e e.injective).trans (h.ker x)

end Factor

namespace Interval
variable {M N : Subgroup G} (h : Interval M N)
include h

theorem power [Finite G] [IsSimpleGroup Q] (hn : ¬ IsMulCommutative Q)
    {p : N →* Q} (hp : Function.Surjective p) (hk : M.subgroupOf N ≤ p.ker) :
    ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (q : N →* (I → Q)), Factor M N q := by
  let k := fun g => (h.orbit p g).ker
  let I := Set.range k
  choose u hu using fun i : I => i.property
  let f : I → N →* Q := fun i => h.orbit p (u i)
  have hf (i : I) : (f i).ker = i.val := hu i
  have hi : Function.Injective (fun i => (f i).ker) := by
    intro i j e
    exact Subtype.ext ((hf i).symm.trans (e.trans (hf j)))
  let q : N →* (I → Q) := MonoidHom.pi f
  have hq : Function.Surjective q :=
    Subdirect.surjective f hn (fun _ => h.orbit_surjective hp _) hi
  refine ⟨I,inferInstance,⟨k 1,1,rfl⟩,q,h.proper.le,h.lower,h.upper,hq,fun x => ?_⟩
  rw [← h.common_ker hp hk,h.mem_common]
  constructor
  · intro hx g
    let i : I := ⟨k g,g,rfl⟩
    change x ∈ k g
    rw [show k g = (f i).ker from (hf i).symm]
    exact congrFun hx i
  · exact fun hx => funext fun i => hx (u i)

theorem abelian [Nontrivial Q] [IsMulCommutative Q]
    {p : N →* Q} (hp : Function.Surjective p) (hk : M.subgroupOf N ≤ p.ker) :
    ∃ (A : Type) (_ : Group A) (_ : IsMulCommutative A) (q : N →* A), Factor M N q := by
  let q : N →* (G → Q) := MonoidHom.pi (h.orbit p)
  refine ⟨q.range,inferInstance,inferInstance,q.rangeRestrict,
    h.proper.le,h.lower,h.upper,q.rangeRestrict_surjective,fun x => ?_⟩
  rw [← h.common_ker hp hk,h.mem_common]
  exact ⟨fun hx g => congrFun (congrArg Subtype.val hx) g,
    fun hx => Subtype.ext (funext hx)⟩

/-- The structure of a minimal normal interval in a finite group. -/
theorem decompose [Finite G] :
    (∃ (A : Type) (_ : Group A) (_ : IsMulCommutative A) (q : N →* A), Factor M N q) ∨
    (∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S),
      ¬ IsMulCommutative S ∧ ∃ (I : Type) (_ : Finite I) (_ : Nonempty I)
      (q : N →* (I → S)), Factor M N q) := by
  obtain ⟨K,hk,h₁,hS⟩ := h.simple_quotient
  let p := QuotientGroup.mk' K
  have hp := QuotientGroup.mk'_surjective K
  have he : M.subgroupOf N ≤ p.ker := (QuotientGroup.ker_mk' K).symm ▸ h₁
  by_cases hn : IsMulCommutative (N ⧸ K)
  · exact Or.inl (h.abelian hp he)
  exact Or.inr ⟨N ⧸ K,inferInstance,inferInstance,hS,hn,h.power hn hp he⟩

end Interval
end LogRank.Chief
