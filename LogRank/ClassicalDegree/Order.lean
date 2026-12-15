module
public import LogRank.ClassicalDegree.Forms
public import LogRank.ClassicalDegree.Perfect

/-!
# Central quotients of classical groups

The index m of the ambient matrices has cardinality at most three times
the number of hyperbolic pairs. This factor enters quadratically. The
derived subgroup receives the same estimate, including the exceptional
two-dimensional block over the fields of orders two and three.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]

open SimpleDegree

variable {G S : Type} [Group G] [Group S]

lemma QuotientOrder.self {C : ℝ} (h : QuotientOrder G C) [Nonempty ι]
    (ρ : G →* Matrix ι ι ℂ) (hi : Function.Injective ρ) (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card G:ℝ) ≤ C * log (2*(Fintype.card ι:ℝ))^2 :=
  h G ι (MonoidHom.id G) Function.surjective_id (by simp) ρ hi hu

lemma QuotientOrder.projective {C : ℝ} (h : QuotientOrder G C) [Nonempty ι]
    (ρ : (G ⧸ center G) →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (G ⧸ center G):ℝ) ≤ C * log (2*(Fintype.card ι:ℝ))^2 :=
  h _ ι (QuotientGroup.mk' (center G)) (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _).le ρ hi hu

variable [Finite F]

lemma regular_block (hn : 2 ≤ Fintype.card n) (hq : 3 < Nat.card F) :
    _root_.commutator (Matrix.SpecialLinearGroup n F) = ⊤ := by
  rcases hn.eq_or_lt with h|h
  · let _ := Fintype.ofFinite F
    have hl : ({0,1,-1} : Finset F).card < (Finset.univ : Finset F).card := by
      rw [Finset.card_univ,← Nat.card_eq_fintype_card]
      exact lt_of_le_of_lt (by
        refine Finset.card_insert_le _ _ |>.trans ?_
        have := Finset.card_insert_le (1:F) ({-1} : Finset F)
        rw [Finset.card_singleton] at this
        omega) hq
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
    have hs : a^2 ≠ 1 := fun e => (sq_eq_one_iff.mp e).elim ha.2.1 ha.2.2
    let e := Matrix.SpecialLinearGroup.reindex (R := F) (Fintype.equivFinOfCardEq h.symm).symm
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := e.surjective x
    exact image_derived e.toMonoidHom (Matrix.SL2.commutator_eq_top ha.1 hs) y
  exact sl_perfect h

lemma tiny [Finite G] (hg : Nat.card G ≤ 4^36) : QuotientOrder G 162 := by
  intro S ι _ _ _ _ p hp _ ρ _ _
  let := Finite.of_surjective p hp
  have he := log_le_log (Nat.cast_pos.mpr (Nat.card_pos (α := S)))
    (Nat.cast_le (α := ℝ) |>.mpr ((Nat.card_le_card_of_surjective p hp).trans hg))
  rw [Nat.cast_pow,show ((4:ℕ):ℝ) = 2^2 by norm_num,log_pow,log_pow] at he
  have hh := GroupEntropy.half_le_log_two
  have hd : log 2 ≤ log (2*(Fintype.card ι:ℝ)) := by
    apply log_le_log (by norm_num)
    have := Nat.cast_le (α := ℝ) |>.mpr (Fintype.card_pos (α := ι))
    push_cast at this
    linarith
  norm_num at he
  nlinarith

lemma block_order [Finite G] (hn : 2 ≤ Fintype.card n)
    (e : Matrix.SpecialLinearGroup n F →* G) (he : Function.Injective e)
    {m : ℕ} (hg : Nat.card G ≤ Nat.card F ^ m^2) (hm : m ≤ 3 * Fintype.card n) :
    QuotientOrder G 162 := by
  intro S ι _ _ _ _ p hp hk ρ hi hu
  exact (cover_bound hn e he p hp hk hg hm ρ hi hu).trans_eq (by norm_num)

lemma derived_order [Finite G] (hn : 2 ≤ Fintype.card n)
    (e : Matrix.SpecialLinearGroup n F →* G) (he : Function.Injective e)
    {m : ℕ} (hg : Nat.card G ≤ Nat.card F ^ m^2) (hm : m ≤ 3 * Fintype.card n) :
    QuotientOrder (_root_.commutator G) 162 := by
  have hc := Nat.card_le_card_of_injective _ (_root_.commutator G).subtype_injective
  by_cases high : 3 ≤ Fintype.card n ∨ 3 < Nat.card F
  · have h : _root_.commutator (Matrix.SpecialLinearGroup n F) = ⊤ :=
      high.elim (fun hn' => sl_perfect hn') (regular_block hn)
    let f := e.codRestrict (_root_.commutator G) (image_derived e h)
    exact block_order hn f (fun _ _ heq => he (congrArg Subtype.val heq)) (hc.trans hg) hm
  push Not at high
  apply tiny
  refine (hc.trans hg).trans ((Nat.pow_le_pow_left (show Nat.card F ≤ 4 by omega) _).trans ?_)
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (show m ≤ 6 by omega) 2)

/-- Any determinant-one matrix subgroup containing the paired block
embedding, and its derived subgroup, satisfy the same order bound. -/
theorem contains_blocks (hn : 2 ≤ Fintype.card n) (ht : Fintype.card t ≤ Fintype.card n)
    (σ : F →+* F) (G : Subgroup (Matrix.SpecialLinearGroup (Index n t) F))
    (he : ∀ A : Matrix.SpecialLinearGroup n F, embed σ A ∈ G) :
    QuotientOrder G 162 ∧ QuotientOrder (_root_.commutator G) 162 := by
  let e := (embed σ).codRestrict G he
  have hi : Function.Injective e :=
    fun _ _ h => embed_injective (t := t) σ (congrArg Subtype.val h)
  have hh := (Nat.card_le_card_of_injective _ G.subtype_injective).trans sl_size
  have hm : Fintype.card (Index n t) ≤ 3 * Fintype.card n := by
    simp only [Index,Fintype.card_sum]
    omega
  exact ⟨block_order hn e hi hh hm,derived_order hn e hi hh hm⟩

theorem orthogonal_order (hn : 2 ≤ Fintype.card n) (ht : Fintype.card t ≤ Fintype.card n)
    (q : (t → F) → F) :
    QuotientOrder (orthogonal n q) 162 ∧ QuotientOrder (_root_.commutator (orthogonal n q)) 162 :=
  contains_blocks hn ht (RingHom.id F) _ (fun A => orthogonal_embed A q)

theorem unitary_order (hn : 2 ≤ Fintype.card n) (ht : Fintype.card t ≤ Fintype.card n)
    (σ : F →+* F) (c : F) (h : (t → F) → (t → F) → F) :
    QuotientOrder (unitary n σ c h) 162 ∧
    QuotientOrder (_root_.commutator (unitary n σ c h)) 162 :=
  contains_blocks hn ht σ _ (fun A => unitary_embed σ A c h)

end LogRank.ClassicalDegree
