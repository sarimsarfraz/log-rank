module
public import LogRank.LocalProfile.Spec
public import LogRank.RelativeNormalizer.PrimitivePerm

/-!
# Primitive permutation profile from a local simple-factor condition

A simple type S in a minimal ambient normal subgroup has both a
surjective projection onto S and a faithful permutation realization
of S on the same points. The local condition therefore suffices.
-/

@[expose] public section
noncomputable section
namespace LogRank.LocalProfile
open PermNormalizer Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}


variable [Finite D] [Fintype α] [Nonempty α] [MulAction D α] [FaithfulSMul D α]

lemma minimal_profile {N : Subgroup D} [hN : N.Normal]
    (h : Condition D r B) (hn : Fintype.card α ≤ r) (he : Interval ⊥ N) :
    Profile N B := by
  rcases he.decompose with ⟨A,hA,hc,p,hp⟩|⟨S,hS,hSh,hsi,hc,I,hI,hI',p,hp⟩
  · have : IsMulCommutative N :=
      ⟨⟨fun x y => hp.equiv_bot.1 (by rw [map_mul,map_mul,mul_comm'])⟩⟩
    exact Profile.of_small Small.solvable
  let e := MulEquiv.ofBijective p hp.equiv_bot
  let i := Classical.arbitrary I
  let f := (toPermHom N α).comp (copy e.symm i)
  have hf : Function.Injective f :=
    (toPerm_injective (α := N) (β := α)).comp (copy_inj e.symm i)
  let q := Pi.evalMonoidHom (fun _ : I => S) i
  have hq : Function.Surjective q := fun x => ⟨fun _ => x,rfl⟩
  apply profile_power e
  rcases h N hN.isSubnormal S hc (q.comp p) (hq.comp hp.onto) α (permRep f)
      (permRep_injective hf) (hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) r)) with
    hs|⟨k,hk,⟨u⟩⟩
  · exact Profile.of_small hs
  exact simple_profile hk u

theorem primitive_perm [IsPreprimitive D α] (h : Condition D r B) (hb : 1 ≤ B)
    (hn : Fintype.card α ≤ r) : Profile D (primitiveBudget r B) := by
  rcases subsingleton_or_nontrivial D with hD|hD
  · exact Profile.of_small Small.solvable
  obtain ⟨N,he⟩ := Interval.successor (normal_bot (G := D)) bot_ne_top
  let := he.upper
  have := transitive_of_ne_bot (α := α) he.proper.ne'
  have hp := minimal_profile h hn he
  exact Profile.normal N (hp.mono (budget_ge _ hb)) (Profile.of_small
    (Small.of_order (RelativeNormalizer.primitive_minimal hb hn hp he)))

end LogRank.LocalProfile
