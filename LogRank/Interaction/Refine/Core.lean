module
public import LogRank.Interaction.Refine.Generator
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Preorder.Finite

/-!
# A polynomial-logarithmic core bound in a solvable group

For a maximal subgroup M choose the last derived term A outside M.
Then MA is the full group, and A ∩ M is contained in the core.
Modulo the core, the image of A is abelian. It suffices to intersect
M with conjugates coming from a short generating set of A relative
to A ∩ M. This proves the affine primitive bound directly, without
calculating any automorphism group.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Refine
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G : Type} [Group G] {M A : Subgroup G}

theorem last_derived [Group.IsSolvable G] (hm : IsCoatom M) :
    ∃ A : Subgroup G, A.Normal ∧ M ⊔ A = ⊤ ∧ ⁅A,A⁆ ≤ M := by
  have ht : ∃ n, Subgroup.derivedSeries G n ≤ M := by
    obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := G)
    exact ⟨n,hn.le.trans bot_le⟩
  have h := Nat.find_spec ht
  cases he : Nat.find ht with
  | zero =>
    rw [he,Subgroup.derivedSeries_zero] at h
    exact False.elim (hm.1 (top_unique h))
  | succ n =>
    rw [he,Subgroup.derivedSeries_succ] at h
    have hn := Nat.find_min ht (show n < Nat.find ht by omega)
    exact ⟨_,Subgroup.derivedSeries_normal G n,hm.2 _
      (lt_of_le_not_ge le_sup_left (fun hu => hn (le_sup_right.trans hu))),h⟩

theorem mem_core_of_test [A.Normal] (h : M ⊔ A = ⊤) {x : G} (hx : x ∈ M)
    (hc : ∀ a ∈ A, ⁅a,x⁆ ∈ M) : x ∈ M.normalCore := by
  intro g
  have hg : g ∈ M ⊔ A := by rw [h]; exact mem_top _
  obtain ⟨m,hm,a,ha,rfl⟩ := mem_sup_of_normal_right.mp hg
  have he : a * x * a⁻¹ ∈ M := by
    rw [← M.mul_mem_cancel_right (M.inv_mem hx)]
    exact hc a ha
  rw [mul_inv_rev]
  simpa only [mul_assoc] using M.mul_mem (M.mul_mem hm he) (M.inv_mem hm)

theorem inf_le_core [A.Normal] (h : M ⊔ A = ⊤) (hd : ⁅A,A⁆ ≤ M) :
    M ⊓ A ≤ M.normalCore := by
  intro x hx
  exact mem_core_of_test h hx.1 fun _ ha => hd (commutator_mem_commutator ha hx.2)

/-- Centralization modulo the core is a subgroup condition on the tester. -/
def testers (M : Subgroup G) (x : G) : Subgroup G :=
  let π := QuotientGroup.mk' M.normalCore
  (centralizer {π x}).comap π

theorem mem_testers {x a : G} : a ∈ testers M x ↔ ⁅a,x⁆ ∈ M.normalCore := by
  let π := QuotientGroup.mk' M.normalCore
  change a ∈ (centralizer {π x}).comap π ↔ _
  rw [mem_comap,mem_centralizer_singleton_iff]
  change π a * π x = π x * π a ↔ _
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  exact QuotientGroup.eq_one_iff _

theorem test_le_core [A.Normal] (h : M ⊔ A = ⊤) (hd : ⁅A,A⁆ ≤ M)
    {S : Finset G} (hs : (S : Set G) ⊆ A)
    (hg : A ≤ closure (S : Set G) ⊔ (M ⊓ A)) :
    M ⊓ (⨅ s : S, M.comap (MulAut.conj (s:G)).toMonoidHom) ≤ M.normalCore := by
  intro x hx
  have hb : M ⊓ A ≤ testers M x := by
    intro a ha
    exact mem_testers.mpr ((commutator_le_left M.normalCore M)
      (commutator_mem_commutator (inf_le_core h hd ha) hx.1))
  have hc : closure (S : Set G) ≤ testers M x := by
    apply (closure_le _).mpr
    intro a ha
    apply mem_testers.mpr
    refine inf_le_core h hd ⟨?_,(commutator_le_left A M)
      (commutator_mem_commutator (hs ha) hx.1)⟩
    have hconj := mem_iInf.mp hx.2 ⟨a,ha⟩
    exact M.mul_mem (show a * x * a⁻¹ ∈ M from hconj) (M.inv_mem hx.1)
  have hh := hg.trans (sup_le hc hb)
  exact mem_core_of_test h hx.1 fun _ ha => M.normalCore_le (mem_testers.mp (hh ha))

variable [Finite G]

theorem exists_maximal_over (J : Subgroup G) (hj : J ≠ ⊤) :
    ∃ M : Subgroup G, J ≤ M ∧ IsCoatom M := by
  let _ : Finite (Subgroup G) := Finite.of_injective
    (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let T : Set (Subgroup G) := {M | J ≤ M ∧ M ≠ ⊤}
  obtain ⟨M,⟨hjm,hm⟩,hmax⟩ := T.toFinite.exists_maximal
    (show T.Nonempty from ⟨J,le_rfl,hj⟩)
  refine ⟨M,hjm,hm,?_⟩
  intro K h
  exact Classical.byContradiction fun hn => h.not_ge (hmax ⟨hjm.trans h.le,hn⟩ h.le)

omit [Finite G] in
theorem test_index (M : Subgroup G) (S : Finset G) :
    (M ⊓ (⨅ s : S, M.comap (MulAut.conj (s:G)).toMonoidHom)).index ≤ M.index^(S.card+1) := by
  let f (s : S) := M.comap (MulAut.conj (s:G)).toMonoidHom
  have hi (s : S) : (f s).index = M.index :=
    M.index_comap_of_surjective (MulAut.conj (s:G)).surjective
  refine (index_inf_le (H := M) (K := ⨅ s : S, f s)).trans ((Nat.mul_le_mul_left _ (index_iInf_le f)).trans_eq ?_)
  rw [pow_succ']
  simp only [hi,prod_const,card_univ,Fintype.card_coe]

theorem log_index_nn (M : Subgroup G) : 0 ≤ log (M.index:ℝ) :=
  log_nonneg (Nat.one_le_cast.mpr index_pos)

theorem log_index_pos (hm : M ≠ ⊤) : 0 < log (M.index:ℝ) := by
  have hp : 0 < M.index := index_pos
  have hn : M.index ≠ 1 := fun e => hm (index_eq_one.mp e)
  exact Real.log_pos (Nat.one_lt_cast.mpr (by omega))

theorem maximal_core_bound [Group.IsSolvable G] (hm : IsCoatom M) :
    log (M.normalCore.index:ℝ) ≤ log (M.index:ℝ) * (1 + 2 * log (M.index:ℝ)) := by
  obtain ⟨A,ha,hma,hc⟩ := last_derived hm
  let _ : A.Normal := ha
  obtain ⟨S,hs,hg,hcount⟩ := short_generators M A
  have hu := (index_antitone (test_le_core hma hc hs hg)).trans (test_index M S)
  have he := log_le_log (Nat.cast_pos.mpr (index_pos (H := M.normalCore)))
    (Nat.cast_le (α := ℝ) |>.mpr hu)
  rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_one,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) (log_index_nn _))

end LogRank.Interaction.Refine
