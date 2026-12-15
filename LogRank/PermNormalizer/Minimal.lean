module
public import LogRank.PermNormalizer.Estimate
public import LogRank.PermNormalizer.Representation

/-!
# Minimal normal subgroups in primitive permutation groups

Choose a minimal normal N inside the transitive subgroup. If its
simple type is small, counting conjugation bounds the entire group.
For a large alternating type only the quotient by N is needed.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}


lemma simple_profile {S : Type} [Group S] [IsSimpleGroup S]
    {k : ℕ} (hk : 7 ≤ k) (e : S ≃* alternatingGroup (Fin k)) :
    Profile S B := by
  intro U hu P _ _ _ p hp
  have ht := (hu.eq_bot_or_top_of_isSimpleGroup inferInstance).resolve_left
    (U.nontrivial_iff_ne_bot.mp hp.nontrivial)
  subst U
  let q := p.comp (Subgroup.topEquiv (G := S)).symm.toMonoidHom
  have hq : Function.Surjective q := hp.comp Subgroup.topEquiv.symm.surjective
  have hi := (MonoidHom.ker_eq_bot_iff _).mp
    (q.normal_ker.eq_bot_or_eq_top.resolve_right (Subdirect.ker_ne_top hq))
  exact Or.inr ⟨k,hk,⟨(MulEquiv.ofBijective q ⟨hi,hq⟩).symm.trans e⟩⟩

lemma simple_order {S : Type} [Group S] [IsSimpleGroup S]
    (hs : Small S B) (hn : ¬ IsMulCommutative S) : log (Nat.card S:ℝ) ≤ B :=
  hs ⊤ S hn (Subgroup.topEquiv (G := S)).toMonoidHom (Subgroup.topEquiv (G := S)).surjective

lemma profile_power {S I : Type} [Group S] [Finite I]
    (e : D ≃* (I → S)) (hs : Profile S B) : Profile D B := by
  let f := fun i => (Pi.evalMonoidHom (fun _ : I => S) i).comp e.toMonoidHom
  refine Profile.subdirect f ?_ ?_ (fun _ => hs)
  · intro i y
    exact ⟨e.symm (fun _ => y),congrFun (e.apply_symm_apply _) i⟩
  intro x hx
  apply e.injective
  rw [map_one]
  exact funext hx

lemma index_from_order [Finite D] (N : Subgroup D) :
    log (N.index : ℝ) ≤ log (Nat.card D:ℝ) :=
  log_nat_mono index_pos (Nat.card_le_card_of_surjective (fun x : D => (x : D ⧸ N))
    QuotientGroup.mk_surjective)

variable [Finite D] [Fintype α] [Nonempty α] [MulAction D α] [FaithfulSMul D α]
  {N : Subgroup D} [N.Normal] [IsPretransitive N α] (hn : Fintype.card α ≤ r)
  (hb : 1 ≤ B)
include hn hb

lemma small_case (hs : log (Nat.card N:ℝ) ≤ 4 * log (r:ℝ) * B) :
    log (N.index : ℝ) ≤ primitiveBudget r B :=
  (index_from_order N).trans (log_order hn hb hs)

lemma abelian_case [IsMulCommutative N] :
    log (N.index : ℝ) ≤ primitiveBudget r B := by
  apply small_case hn hb
  have h : N ≤ centralizer (N : Set D) := le_centralizer_iff_isMulCommutative.mpr inferInstance
  refine ((log_nat_mono Nat.card_pos (card_le_of_le h)).trans (log_center (N := N) hn)).trans ?_
  nlinarith [log_natCast_nonneg r]

lemma power_case (hd : Dichotomy r B) {S I : Type} [Group S] [Finite S] [IsSimpleGroup S]
    [Finite I] [Nonempty I] (hs : ¬ IsMulCommutative S)
    {p : N →* (I → S)} (h : Factor ⊥ N p) :
    Profile N B ∧ log (N.index : ℝ) ≤ primitiveBudget r B := by
  let e := MulEquiv.ofBijective p h.equiv_bot
  let i := Classical.arbitrary I
  let f := (toPermHom N α).comp (copy e.symm i)
  have hf : Function.Injective f :=
    (toPerm_injective (α := N) (β := α)).comp (copy_inj e.symm i)
  have hc : (Nat.card I:ℝ) ≤ 4 * log (r:ℝ) :=
    (power_count (α := α) e.symm hs).trans (mul_le_mul_of_nonneg_left (log_degree hn) (by norm_num))
  rcases simple_class hd hn hs hf with h₁|⟨k,hk,⟨u⟩⟩
  · refine ⟨profile_power e (Profile.of_small h₁),small_case hn hb ?_⟩
    rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.cast_pow,log_pow]
    exact mul_le_mul hc (simple_order h₁ hs) (log_natCast_nonneg _) (by positivity)
  let v := MulEquiv.arrowCongr (Equiv.refl I) u
  have hk' : 7 ≤ Fintype.card (Fin k) := by simpa using hk
  have hw := log_index (h.change_model v) (W := AltAut.W (Fin k) I) (AltAut.split hk')
  exact ⟨profile_power e (simple_profile hk u),hw.trans
    ((add_le_add (log_center (N := N) hn) (log_card_W (Fin k) I)).trans
      (large_cost hb (Nat.cast_nonneg _) hc))⟩

theorem minimal (hd : Dichotomy r B) (h : Interval ⊥ N) :
    Profile N B ∧ log (N.index : ℝ) ≤ primitiveBudget r B := by
  rcases h.decompose with ⟨A,hA,hc,p,hp⟩|⟨S,hS,hSh,hsi,hc,I,hI,hI',p,hp⟩
  · have : IsMulCommutative N :=
      ⟨⟨fun x y => hp.equiv_bot.1 (by rw [map_mul,map_mul,mul_comm'])⟩⟩
    exact ⟨Profile.of_small Small.solvable, abelian_case hn hb⟩
  exact power_case hn hb hd hc hp

end LogRank.PermNormalizer
