module
public import LogRank.PermNormalizer.Minimal

/-! Choosing the minimal normal subgroup inside the prescribed transitive one. -/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}

section
variable [Finite D] [Fintype α] [Nonempty α] [MulAction D α]
  [FaithfulSMul D α] [IsPreprimitive D α]

omit [Finite D] [Fintype α] [Nonempty α] in
lemma transitive_of_ne_bot {N : Subgroup D} [N.Normal] (h : N ≠ ⊥) :
    IsPretransitive N α := by
  apply IsQuasiPreprimitive.isPretransitive_of_normal
  intro he
  apply h
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  refine eq_of_smul_eq_smul (α := α) fun a => ?_
  rw [one_smul]
  have ha : a ∈ fixedPoints N α := he.symm ▸ Set.mem_univ a
  exact mem_fixedPoints.mp ha ⟨x,hx⟩

theorem primitive_cut (hd : Dichotomy r B) (hb : 1 ≤ B)
    (hn : Fintype.card α ≤ r) (T : Subgroup D) [ht : T.Normal] [IsPretransitive T α] :
    ∃ N : Subgroup D, N.Normal ∧ N ≤ T ∧ Profile N B ∧
      log (N.index:ℝ) ≤ primitiveBudget r B := by
  by_cases h : T = ⊥
  · subst T
    exact ⟨⊥,normal_bot,le_rfl,Profile.of_small Small.solvable,abelian_case hn hb⟩
  obtain ⟨N,hN,hNT⟩ := Interval.successor_inside normal_bot ht (bot_lt_iff_ne_bot.mpr h)
  let := hN.upper
  have := transitive_of_ne_bot (α := α) hN.proper.ne'
  exact ⟨N,hN.upper,hNT,minimal hn hb hd hN⟩

end

/-- Stronger primitive assertion. Even the entire quotient has
bounded logarithmic order. -/
theorem primitive_index (hd : Dichotomy r B) (hb : 1 ≤ B)
    [Finite D] [Fintype α] [Nonempty α] [MulAction D α]
    [FaithfulSMul D α] [IsPreprimitive D α]
    (hn : Fintype.card α ≤ r) (T : Subgroup D) [T.Normal] [IsPretransitive T α] :
    log (T.index : ℝ) ≤ primitiveBudget r B := by
  obtain ⟨N,_,hl,_,hc⟩ := primitive_cut hd hb hn T
  exact (log_nat_mono index_pos (Nat.le_of_dvd index_pos (index_dvd_of_le hl))).trans hc

theorem primitive_quotient (hd : Dichotomy r B) (hb : 1 ≤ B) :
    PrimitiveBound r (primitiveBudget r B) := by
  intro D α _ _ _ _ _ _ _ hn T _ _
  exact Small.of_order (primitive_index hd hb hn T)

theorem primitive_profile (hd : Dichotomy r B) (hb : 1 ≤ B) :
    PrimitiveProfile r (primitiveBudget r B) := by
  intro D α _ _ _ _ _ _ _ hn
  have : IsPretransitive (⊤ : Subgroup D) α := by
    constructor
    intro x y
    obtain ⟨g,h⟩ := exists_smul_eq D x y
    exact ⟨⟨g,mem_top _⟩,h⟩
  obtain ⟨N,hN,_,hp,hc⟩ := primitive_cut hd hb hn (⊤ : Subgroup D)
  exact Profile.normal N (hp.mono (budget_ge _ hb)) (Profile.of_small (Small.of_order hc))

end LogRank.PermNormalizer
