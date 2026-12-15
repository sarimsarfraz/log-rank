module
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.Order.Preorder.Finite

/-!
# Perfect residuals

The supremum of all perfect subgroups of H is itself perfect. In
finite groups this agrees with the last subgroup of the derived
series. Descent along that series proves that arbitrary homomorphisms
preserve the residual. Injective changes by automorphisms require
no finiteness.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G Q : Type} [Group G] [Group Q]

def residual (H : Subgroup G) : Subgroup G :=
  sSup {K | K ≤ H ∧ ⁅K,K⁆ = K}

lemma residual_le (H : Subgroup G) : residual H ≤ H :=
  sSup_le fun _ h => h.1

lemma le_residual {H K : Subgroup G} (hk : K ≤ H) (hp : ⁅K,K⁆ = K) : K ≤ residual H :=
  le_sSup (show K ∈ {L | L ≤ H ∧ ⁅L,L⁆ = L} from ⟨hk,hp⟩)

lemma residual_mono {H K : Subgroup G} (h : H ≤ K) : residual H ≤ residual K :=
  sSup_le fun _ hp => le_residual (hp.1.trans h) hp.2

lemma residual_perfect (H : Subgroup G) : ⁅residual H,residual H⁆ = residual H := by
  apply le_antisymm (commutator_le_of_le le_rfl le_rfl)
  refine sSup_le fun K hK => ?_
  have hh := le_residual (H := H) (K := K) hK.1 hK.2
  exact hK.2.symm.le.trans (commutator_mono hh hh)

lemma residual_isPerfect (H : Subgroup G) : Group.IsPerfect (residual H) :=
  Subgroup.isPerfect_iff.mpr (residual_perfect H)

lemma residual_eq {H : Subgroup G} (hp : ⁅H,H⁆ = H) : residual H = H :=
  le_antisymm (residual_le H) (le_residual le_rfl hp)

lemma residual_derived (H : Subgroup G) : residual ⁅H,H⁆ = residual H := by
  apply le_antisymm (residual_mono (commutator_le_of_le le_rfl le_rfl))
  exact le_residual ((residual_perfect H).symm.le.trans
    (commutator_mono (residual_le H) (residual_le H))) (residual_perfect H)

lemma residual_map_le (H : Subgroup G) (f : G →* Q) :
    (residual H).map f ≤ residual (H.map f) := by
  apply le_residual (map_mono (residual_le H))
  rw [← map_commutator,residual_perfect]

lemma residual_equiv (H : Subgroup G) (e : G ≃* Q) :
    (residual H).map e.toMonoidHom = residual (H.map e.toMonoidHom) := by
  apply le_antisymm (residual_map_le H _)
  apply (map_le_map_iff_of_injective (f := e.symm.toMonoidHom) e.symm.injective).mp
  have h := residual_map_le (H.map e.toMonoidHom) e.symm.toMonoidHom
  have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x
    exact e.symm_apply_apply x
  rw [map_map,he,Subgroup.map_id] at h ⊢
  exact h

lemma residual_conj (H : Subgroup G) (g : G) :
    (residual H).map (MulAut.conj g).toMonoidHom =
      residual (H.map (MulAut.conj g).toMonoidHom) :=
  residual_equiv H (MulAut.conj g)

lemma residual_normalizer (H : Subgroup G) :
    normalizer (H : Set G) ≤ normalizer (residual H : Set G) := by
  intro g hg
  exact mem_normalizer_iff_map_conj_eq.mpr ((residual_conj H g).trans
    (congrArg residual (mem_normalizer_iff_map_conj_eq.mp hg)))

theorem residual_map [Finite G] (H : Subgroup G) (f : G →* Q) :
    (residual H).map f = residual (H.map f) := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    by_cases hp : ⁅H,H⁆ = H
    · have hp' : ⁅H.map f,H.map f⁆ = H.map f := by rw [← map_commutator,hp]
      rw [residual_eq hp,residual_eq hp']
    have hlt : ⁅H,H⁆ < H := lt_of_le_of_ne (commutator_le_of_le le_rfl le_rfl) hp
    have he := ih _ hlt
    rwa [residual_derived,map_commutator,residual_derived] at he

theorem residual_map_of_perfect [Finite G] (H : Subgroup G) (f : G →* Q)
    (hp : ⁅H.map f,H.map f⁆ = H.map f) :
    (residual H).map f = H.map f :=
  (residual_map H f).trans (residual_eq hp)

end LogRank.Chief
