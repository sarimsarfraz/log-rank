module
public import LogRank.RelativeNormalizer.Spec
public import LogRank.PermNormalizer.Primitive

/-!
# Primitive quotients from a profile of the transitive subgroup

No simple-group representation bound is needed once the normal
transitive subgroup already has the prescribed profile. The minimal
normal subgroup is chosen inside it.
-/

@[expose] public section
noncomputable section
namespace LogRank.RelativeNormalizer
open PermNormalizer Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}

section
variable [Finite D] [Fintype α] [Nonempty α] [MulAction D α] [FaithfulSMul D α]
  {N : Subgroup D} [N.Normal] [IsPretransitive N α]

lemma primitive_power (hb : 1 ≤ B) (hn : Fintype.card α ≤ r)
    (hp : Profile N B) {S I : Type} [Group S] [Finite S] [IsSimpleGroup S]
    [Finite I] [Nonempty I] (hs : ¬ IsMulCommutative S)
    {p : N →* (I → S)} (h : Factor ⊥ N p) :
    log (N.index : ℝ) ≤ primitiveBudget r B := by
  let e := MulEquiv.ofBijective p h.equiv_bot
  let i := Classical.arbitrary I
  let proj := Pi.evalMonoidHom (fun _ : I => S) i
  have hproj : Function.Surjective proj := fun x => ⟨fun _ => x,rfl⟩
  have hc : (Nat.card I:ℝ) ≤ 4 * log (r:ℝ) :=
    (power_count (α := α) e.symm hs).trans
      (mul_le_mul_of_nonneg_left (log_degree hn) (by norm_num))
  let q := proj.comp (p.comp (Subgroup.topEquiv (G := N)).toMonoidHom)
  have hq : Function.Surjective q := hproj.comp (h.onto.comp (Subgroup.topEquiv (G := N)).surjective)
  rcases hp ⊤ IsSubnormal.top S hs q hq with h₁|⟨k,hk,⟨u⟩⟩
  · apply small_case hn hb
    rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.cast_pow,log_pow]
    exact mul_le_mul hc (simple_order h₁ hs) (log_natCast_nonneg _) (by positivity)
  let v := MulEquiv.arrowCongr (Equiv.refl I) u
  have hk' : 7 ≤ Fintype.card (Fin k) := by simpa using hk
  have hw := log_index (h.change_model v) (W := AltAut.W (Fin k) I) (AltAut.split hk')
  exact hw.trans ((add_le_add (log_center (N := N) hn) (log_card_W (Fin k) I)).trans
    (large_cost hb (Nat.cast_nonneg _) hc))

lemma primitive_minimal (hb : 1 ≤ B) (hn : Fintype.card α ≤ r)
    (hp : Profile N B) (h : Interval ⊥ N) :
    log (N.index : ℝ) ≤ primitiveBudget r B := by
  rcases h.decompose with ⟨A,hA,hc,p,hp⟩|⟨S,hS,hSh,hsi,hc,I,hI,hI',p,hf⟩
  · have : IsMulCommutative N :=
      ⟨⟨fun x y => hp.equiv_bot.1 (by rw [map_mul,map_mul,mul_comm'])⟩⟩
    exact abelian_case hn hb
  exact primitive_power hb hn hp hc hf

end

theorem primitive_index [Finite D] [Fintype α] [Nonempty α] [MulAction D α]
    [FaithfulSMul D α] [IsPreprimitive D α] (hb : 1 ≤ B)
    (hn : Fintype.card α ≤ r) (T : Subgroup D) [ht : T.Normal] [IsPretransitive T α]
    (hp : Profile T B) : log (T.index : ℝ) ≤ primitiveBudget r B := by
  by_cases h : T = ⊥
  · subst T
    exact abelian_case hn hb
  obtain ⟨N,hN,hNT⟩ := Interval.successor_inside normal_bot ht (bot_lt_iff_ne_bot.mpr h)
  let := hN.upper
  have := transitive_of_ne_bot (α := α) hN.proper.ne'
  have hp' : Profile N B := by
    have hs := hp.subnormal (hN.upper.subgroupOf T).isSubnormal
    have hh := hs.of_surjective _ (T.subtype.subgroupMap_surjective (N.subgroupOf T))
    rwa [map_subgroupOf_eq_of_le hNT] at hh
  exact (log_nat_mono index_pos (Nat.le_of_dvd index_pos (index_dvd_of_le hNT))).trans
    (primitive_minimal hb hn hp' hN)

theorem primitive_perm (hb : 1 ≤ B) : PrimitivePerm r B (primitiveBudget r B) := by
  intro D α _ _ _ _ _ _ _ hn T _ _ hp
  exact Small.of_order (primitive_index hb hn T hp)

end LogRank.RelativeNormalizer
