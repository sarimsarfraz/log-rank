module
public import LogRank.Chief.Subdirect

/-!
# Adjacent normal subgroups and simple quotient witnesses

For an adjacent normal pair M < N in G, choose a maximal proper
normal subgroup of N containing M. It need not be normal in G.
Its conjugates have intersection exactly M.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G Q : Type} [Group G] [Group Q]


structure Interval (M N : Subgroup G) : Prop where
  lower : M.Normal
  upper : N.Normal
  proper : M < N
  minimal : ∀ K : Subgroup G, K.Normal → M ≤ K → K ≤ N → K = M ∨ K = N

namespace Interval

variable {M N : Subgroup G}

lemma successor_inside [Finite G] (hm : M.Normal) (hn : N.Normal) (hp : M < N) :
    ∃ K : Subgroup G, Interval M K ∧ K ≤ N := by
  let s : Set (Subgroup G) := {K | K.Normal ∧ M < K ∧ K ≤ N}
  obtain ⟨K,⟨hk,hlt,hle⟩,hmin⟩ := (Set.toFinite s).exists_minimal ⟨N,hn,hp,le_rfl⟩
  refine ⟨K,⟨hm,hk,hlt,fun L hl h₁ h₂ => ?_⟩,hle⟩
  rcases h₁.eq_or_lt with hh|hh
  · exact Or.inl hh.symm
  exact Or.inr (le_antisymm h₂ (hmin ⟨hl,hh,h₂.trans hle⟩ h₂))

lemma successor [Finite G] (hm : M.Normal) (hp : M ≠ ⊤) :
    ∃ N : Subgroup G, Interval M N := by
  obtain ⟨K,hk,_⟩ := successor_inside hm normal_top (lt_top_iff_ne_top.mpr hp)
  exact ⟨K,hk⟩

variable (h : Interval M N)
include h

lemma simple_quotient [Finite G] :
    ∃ (K : Subgroup N) (_ : K.Normal), M.subgroupOf N ≤ K ∧ IsSimpleGroup (N ⧸ K) := by
  let := h.lower
  let s : Set (Subgroup N) := {K | K.Normal ∧ M.subgroupOf N ≤ K ∧ K ≠ ⊤}
  have ht : M.subgroupOf N ≠ ⊤ := fun e => h.proper.not_ge (subgroupOf_eq_top.mp e)
  obtain ⟨K,⟨hn,hk,hne⟩,hmax⟩ := (Set.toFinite s).exists_maximal
    ⟨M.subgroupOf N,inferInstance,le_rfl,ht⟩
  let : K.Normal := hn
  let := QuotientGroup.nontrivial_iff.mpr hne
  let p := QuotientGroup.mk' K
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective K
  have he : p.ker = K := QuotientGroup.ker_mk' K
  refine ⟨K,hn,hk,⟨?_⟩⟩
  intro L hL
  by_cases hl : L.comap p = ⊤
  · exact Or.inr (comap_injective hp (hl.trans (comap_top p).symm))
  have hh : K ≤ L.comap p := he.ge.trans (p.ker_le_comap L)
  left
  apply comap_injective hp
  change L.comap p = p.ker
  exact (le_antisymm (hmax ⟨hL.comap p,hk.trans hh,hl⟩ hh) hh).trans he.symm

def orbit (p : N →* Q) (g : G) : N →* Q :=
  p.comp (@MulAut.conjNormal G _ N h.upper g).toMonoidHom

lemma orbit_apply (p : N →* Q) (g : G) (x : N) :
    h.orbit p g x = p (@MulAut.conjNormal G _ N h.upper g x) := rfl

lemma orbit_surjective {p : N →* Q} (hp : Function.Surjective p) (g : G) :
    Function.Surjective (h.orbit p g) :=
  hp.comp (@MulAut.conjNormal G _ N h.upper g).surjective

def common (p : N →* Q) : Subgroup N := ⨅ g, (h.orbit p g).ker

lemma mem_common {p : N →* Q} {x : N} :
    x ∈ h.common p ↔ ∀ g, h.orbit p g x = 1 := by
  simp only [common,mem_iInf,MonoidHom.mem_ker]

lemma common_normal (p : N →* Q) : ((h.common p).map N.subtype).Normal := by
  let := h.upper
  constructor
  rintro _ ⟨x,hx,rfl⟩ g
  refine ⟨MulAut.conjNormal g x,h.mem_common.mpr ?_,rfl⟩
  intro b
  rw [h.orbit_apply,← MulAut.mul_apply,← map_mul]
  exact h.mem_common.mp hx (b*g)

lemma common_ker [Nontrivial Q] {p : N →* Q} (hp : Function.Surjective p)
    (hk : M.subgroupOf N ≤ p.ker) (x : N) : x ∈ h.common p ↔ x.val ∈ M := by
  have h₁ : M.subgroupOf N ≤ h.common p := by
    intro y hy
    refine h.mem_common.mpr fun g => ?_
    exact hk (show @MulAut.conjNormal G _ N h.upper g y ∈ M.subgroupOf N from
      h.lower.conj_mem y hy g)
  have h₂ := Subgroup.map_mono (f := N.subtype) h₁
  rw [map_subgroupOf_eq_of_le h.proper.le] at h₂
  rcases h.minimal _ (h.common_normal p) h₂ (map_subtype_le _) with he|he
  · exact ⟨fun hx => he ▸ (show x.val ∈ (h.common p).map N.subtype from ⟨x,hx,rfl⟩),
      fun hx => h₁ hx⟩
  have hall : h.common p = ⊤ := by
    apply map_injective N.subtype_injective
    rw [he,Subgroup.map_top,range_subtype]
  have hh : h.common p ≤ (h.orbit p 1).ker := iInf_le _ _
  rw [hall] at hh
  exact (Subdirect.ker_ne_top (h.orbit_surjective hp 1) (top_unique hh)).elim

end Interval
end LogRank.Chief
