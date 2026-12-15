module
public import LogRank.MixedAnd.PrivateDegree.Spec
public import LogRank.Fractional.Matching.Public

/-! Public certificates and continuation along public transcripts. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset Fractional
open scoped Classical

variable {X Y Z J : Type} {U U' : Finset X} {V V' : Finset Y} {n m b : ℕ}
  {P : X → Y → Z → Prop} {f : X → Y → Bool}

def Reveals (P : X → Y → Z → Prop) (U : Finset X) (V : Finset Y) (n : ℕ) : Prop :=
  ∃ g, ValueProtocol g n ∧ ∀ x ∈ U, ∀ y ∈ V, P x y (g x y)

lemma reveals_bit (h : Protocol f n) : Reveals (fun x y z => f x y = z) U V n := by
  refine ⟨f,?_,fun _ _ _ _ => rfl⟩
  induction h with
  | leaf v k => exact .leaf v k
  | alice q F k _ ih => exact .alice q F k ih
  | bob q F k _ ih => exact .bob q F k ih

namespace Reveals

lemma mono (h : Reveals P U V n) (hn : n ≤ m) : Reveals P U V m := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g,?_,he⟩
  clear he
  induction hg generalizing m with
  | leaf c _ => exact .leaf c _
  | alice q F k _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .alice q F m fun i => ih i (by omega)
  | bob q F k _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .bob q F m fun i => ih i (by omega)

lemma flip (h : Reveals P U V n) : Reveals (fun y x => P x y) V U n := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨_,hg.flip,fun y hy x hx => he x hx y hy⟩

lemma restrict (h : Reveals P U V n) (hu : U' ⊆ U) (hv : V' ⊆ V) :
    Reveals P U' V' n := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg,fun x hx y hy => he x (hu hx) y (hv hy)⟩

lemma send (E : Finset J) (S : J → Finset X) (hc : E.card < 2^b)
    (h : ∀ x ∈ U, x ∈ U' ∨ ∃ j ∈ E, x ∈ S j)
    (hj : ∀ j ∈ E, Reveals P (S j) V n) (hu : Reveals P U' V n) :
    Reveals P U V (n+b) := by
  let R : Option E → Finset X
    | none => U'
    | some j => S j.val
  have hex (x : X) : ∃ j : Option E, x ∈ U → x ∈ R j := by
    by_cases hx : x ∈ U
    · rcases h x hx with hs | ⟨j,hj,hs⟩
      · exact ⟨none,fun _ => hs⟩
      exact ⟨some ⟨j,hj⟩,fun _ => hs⟩
    exact ⟨none,fun h' => (hx h').elim⟩
  choose i hi using hex
  have he (j : Option E) : Reveals P (R j) V n := by
    cases j with
    | none => exact hu
    | some j => exact hj _ j.property
  choose g hg he using he
  have hcard : Fintype.card (Option E) ≤ Fintype.card (Fin b → Bool) := by
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨_,ValueProtocol.send (e ∘ i) (fun t => g (Function.invFun e t)) (fun _ => hg _),
    fun x hx y hy => ?_⟩
  rw [Function.comp_apply,Function.leftInverse_invFun e.injective]
  exact he _ x (hi x hx) y hy

theorem follow (h : Reveals P U V n)
    (hc : ∀ u ⊆ U, ∀ v ⊆ V, ∀ z, (∀ x ∈ u, ∀ y ∈ v, P x y z) → On f u v m) :
    On f U V (m+n) := by
  obtain ⟨g,hg,he⟩ := h
  induction hg generalizing U V with
  | leaf z k => exact (hc _ Subset.rfl _ Subset.rfl z he).mono (Nat.le_add_right ..)
  | alice q A k _ ih =>
    have hh (i : Bool) : On f (U.filter fun x => q x = i) V (m+k) := by
      refine ih i (fun u hu v hv => hc u (hu.trans (filter_subset ..)) v hv) ?_
      intro x hx y hy
      obtain ⟨hu,rfl⟩ := mem_filter.mp hx
      exact he x hu y hy
    simpa only [Fintype.card_bool,show Nat.clog 2 2 = 1 from by decide,Nat.add_assoc]
      using On.alice q hh
  | bob q A k _ ih =>
    have hh (i : Bool) : On f U (V.filter fun y => q y = i) (m+k) := by
      refine ih i (fun u hu v hv => hc u hu v (hv.trans (filter_subset ..))) ?_
      intro x hx y hy
      obtain ⟨hv,rfl⟩ := mem_filter.mp hy
      exact he x hx y hv
    simpa only [Fintype.card_bool,show Nat.clog 2 2 = 1 from by decide,Nat.add_assoc]
      using On.bob q hh

end Reveals
end LogRank.PrivateDegree
