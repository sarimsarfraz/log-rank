module

public import LogRank.Interaction.Orbit.Transport

/-!
# Random extensions of twisting labels

On each orbit pick one representative. The labels of a type are all
translations taking it to that representative. A coincidence after
two twists gives an exact translation between the two fibers. Neither
freeness of the action nor an equivariant choice of representative
is required.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Finset Real
open scoped Classical

structure Twists (V A : Type) [AddCommGroup V] where
  twist : V → A → A
  zero : ∀ a, twist 0 a = a
  add : ∀ x z a, twist (x + z) a = twist x (twist z a)

namespace Twists
variable {V A : Type} [AddCommGroup V] (T : Twists V A)

def orbit (a : A) : Set A := Set.range fun x => T.twist x a

theorem orbit_nonempty (a : A) : (T.orbit a).Nonempty :=
  ⟨a,0,T.zero a⟩

def mark (a : A) : A := (T.orbit_nonempty a).some

lemma transport_twist {x z : V} {a b : A} (h : T.twist x a = T.twist z b) (u : V) :
    T.twist (u + (z - x)) b = T.twist u a := by
  rw [show u + (z - x) = (u - x) + z by abel,T.add,← h,← T.add,sub_add_cancel]

lemma mark_eq {x z : V} {a b : A} (h : T.twist x a = T.twist z b) :
    T.mark a = T.mark b := by
  have h' : T.orbit a = T.orbit b := by
    ext t
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,T.transport_twist h u⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,T.transport_twist h.symm u⟩
  exact congrArg (fun s : {s : Set A // s.Nonempty} => s.property.some)
    (show (⟨_,T.orbit_nonempty a⟩ : {s : Set A // s.Nonempty}) =
      ⟨_,T.orbit_nonempty b⟩ from Subtype.ext h')

variable [Fintype V]

def fiber (a : A) : Finset V := univ.filter (fun u => T.twist u a = T.mark a)

@[simp] lemma mem_fiber (a : A) (u : V) :
    u ∈ T.fiber a ↔ T.twist u a = T.mark a := by simp [fiber]

instance fiberNonempty (a : A) : Nonempty ↥(T.fiber a) := by
  obtain ⟨u,hu⟩ := (T.orbit_nonempty a).some_mem
  exact ⟨u,(T.mem_fiber a u).mpr hu⟩

def lift (a : A) : Law V := (uniform ↥(T.fiber a)).push Subtype.val

def transfer {x z : V} {a b : A} (h : T.twist x a = T.twist z b) :
    ↥(T.fiber a) ≃ ↥(T.fiber b) where
  toFun u := ⟨u.val + (z - x), by
    rw [T.mem_fiber,T.transport_twist h,← T.mark_eq h]
    exact (T.mem_fiber a u).mp u.property⟩
  invFun v := ⟨v.val + (x - z), by
    rw [T.mem_fiber,T.transport_twist h.symm,T.mark_eq h]
    exact (T.mem_fiber b v).mp v.property⟩
  left_inv u := Subtype.ext (by dsimp; abel)
  right_inv u := Subtype.ext (by dsimp; abel)

theorem lift_translate {x z : V} {a b : A} (h : T.twist x a = T.twist z b)
    (f : V → ℝ) :
    (T.lift a).E (fun u => f (u + (z - x))) = (T.lift b).E f := by
  rw [lift,lift,E_push,E_push,uniform_E,uniform_E,Fintype.card_congr (T.transfer h)]
  exact congrArg (· / (Fintype.card ↥(T.fiber b) : ℝ))
    (Fintype.sum_equiv (T.transfer h) _ _ fun _ => rfl)

theorem lift_atom (a : A) {u : V} (hu : 0 < T.lift a u) :
    1 / ((T.fiber a).card:ℝ) ≤ T.lift a u := by
  rw [lift,← E_indicator,E_push] at hu ⊢
  obtain ⟨v,_,hv⟩ := exists_of_E_pos _ hu
  have he : v.val = u := by split at hv <;> first | assumption | exact (lt_irrefl _ hv).elim
  refine le_trans ?_ (single_le_sum (f := fun w : ↥(T.fiber a) =>
    uniform _ w * if w.val = u then 1 else 0)
    (fun w _ => mul_nonneg ((uniform _).nn w) (by split <;> norm_num)) (mem_univ v))
  rw [uniform_apply,Fintype.card_coe,ite_eq_left he,mul_one]

end Twists
end LogRank.Interaction
