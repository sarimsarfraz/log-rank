module
public import LogRank.Chief.Factor
public import Mathlib.GroupTheory.IsPerfect

/-!
# Independent projections to a nonabelian simple group

Distinct kernels force the entire direct product as joint image. In
fact the intersection of all the other kernels maps onto each factor.
This follows by taking repeated commutators, since the simple target
is perfect and the kernels are normal.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G Q : Type} [Group G] [Group Q]

namespace Subdirect
open Finset

lemma ker_ne_top [Nontrivial Q] {p : G →* Q} (hp : Function.Surjective p) : p.ker ≠ ⊤ := by
  intro h
  have hh := Subgroup.map_top_of_surjective p hp
  rw [← h,(Subgroup.map_eq_bot_iff p.ker).mpr le_rfl] at hh
  exact bot_ne_top hh

variable [IsSimpleGroup Q]

lemma kernel_image {p q : G →* Q} (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hne : p.ker ≠ q.ker) : q.ker.map p = ⊤ := by
  have h₁ := (inferInstance : q.ker.Normal).map p hp
  rcases Normal.eq_bot_or_eq_top (q.ker.map p) with h|h
  · have hqp := (Subgroup.map_eq_bot_iff _).mp h
    have h₂ := (inferInstance : p.ker.Normal).map q hq
    rcases Normal.eq_bot_or_eq_top (p.ker.map q) with he|he
    · exact (hne (le_antisymm ((Subgroup.map_eq_bot_iff _).mp he) hqp)).elim
    have hk := comap_map_eq_self hqp
    rw [he,comap_top] at hk
    exact (ker_ne_top hp hk.symm).elim
  exact h

lemma perfect (hn : ¬ IsMulCommutative Q) :
    ⁅(⊤ : Subgroup Q),(⊤ : Subgroup Q)⁆ = ⊤ := by
  rcases Normal.eq_bot_or_eq_top (_root_.commutator Q) with h|h
  · exact (hn ((commutator_eq_bot_iff Q).mp h)).elim
  exact h

variable {I : Type} (f : I → G →* Q)

def vanish (T : Finset I) : Subgroup G := ⨅ i ∈ T, (f i).ker

omit [IsSimpleGroup Q] in
lemma mem_vanish {T : Finset I} {x : G} :
    x ∈ vanish f T ↔ ∀ i ∈ T, f i x = 1 := by
  simp only [vanish,mem_iInf,MonoidHom.mem_ker]

instance (T : Finset I) : (vanish f T).Normal :=
  normal_iInf_normal fun _ => normal_iInf_normal fun _ => inferInstance

variable (hn : ¬ IsMulCommutative Q) (hs : ∀ i, Function.Surjective (f i))
  (hd : Function.Injective (fun i => (f i).ker))
include hn hs hd

lemma vanish_image (T : Finset I) {i : I} (hi : i ∉ T) :
    (vanish f T).map (f i) = ⊤ := by
  induction T using Finset.induction_on with
  | empty =>
    have he : vanish f ∅ = ⊤ := top_unique (fun _ _ => (mem_vanish f).mpr (by simp))
    rw [he,map_top_of_surjective _ (hs i)]
  | @insert j T hj ih =>
    have hij : i ≠ j := fun h => hi (mem_insert.mpr (Or.inl h))
    have hi' : i ∉ T := fun h => hi (mem_insert_of_mem h)
    have he : vanish f T ⊓ (f j).ker ≤ vanish f (insert j T) := by
      intro x hx
      apply (mem_vanish f).mpr
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact hx.2
      exact (mem_vanish f).mp hx.1 k hk
    have h := Subgroup.map_mono (f := f i) ((commutator_le_inf _ _).trans he)
    rw [map_commutator,ih hi',kernel_image (hs i) (hs j) (hd.ne hij),perfect hn] at h
    exact top_unique h

lemma coordinates (T : Finset I) (a : I → Q) :
    ∃ x : G, ∀ i ∈ T, f i x = a i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,he⟩ := show a i * (f i x)⁻¹ ∈ (vanish f T).map (f i) from
      (vanish_image f hn hs hd T hi).symm ▸ mem_top _
    refine ⟨y*x,fun j hj => ?_⟩
    rw [map_mul]
    rcases mem_insert.mp hj with rfl|hj
    · rw [he,inv_mul_cancel_right]
    rw [(mem_vanish f).mp hy j hj,one_mul,hx j hj]

theorem surjective [Finite I] :
    Function.Surjective (MonoidHom.pi (f := fun _ : I => Q) f) := by
  let _ := Fintype.ofFinite I
  intro a
  obtain ⟨x,hx⟩ := coordinates f hn hs hd univ a
  exact ⟨x,funext fun i => hx i (mem_univ i)⟩

end Subdirect
end LogRank.Chief
