module

public import LogRank.AltProjective.Central
public import LogRank.AltTuple.Blocks

/-!
# Conjugacy invariance of the obstruction
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

variable {E A : Type} [Group E] [Group A] {π : E →* A} {H J : Subgroup A}

lemma Clean.conj (h : Clean π H) (c : Cover π) (a : A) :
    Clean π (MulAut.conj a • H) := by
  obtain ⟨b,rfl⟩ := c.onto a
  let φ := (MulAut.conj b)⁻¹
  have hm : ((MulAut.conj (π b) • H).comap π).map φ.toMonoidHom ≤ H.comap π := by
    rintro _ ⟨y,hy,rfl⟩
    change π (b⁻¹ * y * b) ∈ H
    rw [map_mul,map_mul,map_inv]
    exact mem_pointwise_smul_iff_inv_smul_mem.mp
      (show π y ∈ MulAut.conj (π b) • H from hy)
  have hle : (derived π (MulAut.conj (π b) • H)).map φ.toMonoidHom ≤ derived π H := by
    rw [derived,map_commutator]
    exact commutator_mono hm hm
  intro x hx he
  apply φ.injective
  rw [map_one]
  refine h _ (hle (Subgroup.mem_map_of_mem _ hx)) ?_
  change π (b⁻¹ * x * b) = 1
  rw [map_mul,map_mul,map_inv,he,mul_one,inv_mul_cancel]

variable {α : Type} [Fintype α] [DecidableEq α] {p : E →* alternatingGroup α}
  {u v : Finset α}

/-- Triviality of the obstruction on one k-set propagates to all k-sets. -/
lemma Clean.transport (h : Clean p (AA u)) (c : Cover p) (hu : 2 ≤ u.card)
    (hv : u.card = v.card) : Clean p (AA v) := by
  obtain ⟨g,hg⟩ := AltTuple.conj_blocks (I := Unit) (B := fun _ => u) (C := fun _ => v)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim) (fun _ => hv) (fun _ => hu)
  rw [← show g • u = v from hg (), ← AA_conj]
  exact h.conj c g

end LogRank.AltProjective
