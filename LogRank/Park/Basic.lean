module
public import LogRank.Heat.Laws
public import Mathlib.GroupTheory.Index

/-! Binary entropy quotients. Entropy and log subgroup size are both measured in nats. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Entropy lost on revealing only the sum of independent samples. -/
def inter (p q : Law G) := p.H + q.H - (p ⊛ q).H

def proj (V : AddSubgroup G) (p : Law G) := p.push (QuotientAddGroup.mk' V)

def size (V : AddSubgroup G) := log (Nat.card V : ℝ)

variable (p q : Law G) (V : AddSubgroup G)

lemma inter_comm : inter p q = inter q p := by rw [inter,inter,conv_comm,add_comm]

lemma inter_nn : 0 ≤ inter p q := sub_nonneg.mpr (p.H_conv_le q)

lemma inter_le : inter p q ≤ p.H := sub_le_iff_le_add.mpr ((add_le_add_right
  (p.H_conv_ge q) _).trans_eq (by ring))

lemma inter_le' : inter p q ≤ q.H := (inter_comm p q).trans_le (inter_le q p)

lemma proj_H_le : (proj V p).H ≤ p.H := p.H_push_le _

lemma push_conv {H : Type} [AddCommGroup H] [Fintype H] (f : G →+ H) :
    (p ⊛ q).push f = p.push f ⊛ q.push f := by
  apply ext_E
  intro g
  simp only [E_conv,E_push,map_add]

lemma proj_conv : proj V (p ⊛ q) = proj V p ⊛ proj V q :=
  push_conv p q _

lemma size_nn : 0 ≤ size V :=
  log_nonneg (by exact_mod_cast Nat.card_pos (α := V))

omit [Fintype G] in
@[simp] lemma size_bot : size (⊥ : AddSubgroup G) = 0 := by
  simp [size]

end LogRank.Park
