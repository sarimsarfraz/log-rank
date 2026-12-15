module
public import LogRank.Brouwer.Parity
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Coordinate orders on a finite grid in a real simplex. Ties are broken by vertex label. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical


variable {T I : Type} [Fintype T] [Fintype I]

def simplex (I : Type) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

lemma unit_le (x : simplex I) (i : I) : x.val i ≤ 1 :=
  (single_le_sum (s := univ) (f := x.val) (fun j _ => x.property.1 j)
    (mem_univ i)).trans_eq x.property.2

lemma simplex_compact (I : Type) [Fintype I] : IsCompact (simplex I) := by
  apply (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset
  · have h : IsClosed {x : I → ℝ | ∀ i, 0 ≤ x i} := isClosed_Ici
    exact h.inter (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i))
      continuous_const)
  exact fun x hx => ⟨hx.1,unit_le ⟨x,hx⟩⟩

instance [Nonempty I] : Nonempty (simplex I) :=
  ⟨⟨fun i => if i = Classical.arbitrary I then 1 else 0,by
    constructor
    · intro i
      dsimp
      split <;> norm_num
    simp⟩⟩

instance : CompactSpace (simplex I) := isCompact_iff_compactSpace.mp (simplex_compact I)

def level (p : T → simplex I) (i : I) : T ⊕ I → ℝ
  | .inl t => (p t).val i
  | .inr j => if i = j then -1 else 2

def grid [Nonempty T] (p : T → simplex I) :
    Orders I (T ⊕ I) (ℝ ×ₗ Fin (Fintype.card (T ⊕ I))) where
  score i w := toLex (level p i w,Fintype.equivFin _ w)
  inj _ := fun _ _ h => (Fintype.equivFin _).injective
    (congrArg (fun w => (ofLex w).2) h)
  d := Sum.inr
  distinct := Sum.inr_injective
  low i w := by
    cases w with
    | inl t =>
      apply le_of_lt
      apply Prod.Lex.lt_iff.mpr
      left
      simpa [level] using (show -1 < (p t).val i by
        exact lt_of_lt_of_le (by norm_num) ((p t).property.1 i))
    | inr j =>
      by_cases h : i = j
      · subst j; exact le_rfl
      apply le_of_lt
      apply Prod.Lex.lt_iff.mpr
      left
      norm_num [level,h]
  high i j h w hw := by
    cases w with
    | inl t =>
      apply Prod.Lex.lt_iff.mpr
      left
      simpa [level,h] using (show (p t).val i < 2 from
        (unit_le (p t) i).trans_lt (by norm_num))
    | inr a => exact (hw a rfl).elim
  point := ⟨Sum.inl (Classical.arbitrary T),fun _ => by simp⟩

theorem grid_cell [Nonempty I] [Nonempty T] (p : T → simplex I) (c : T → I) :
    ∃ S : Finset T, S.Nonempty ∧
      ∀ t, ∃ a ∈ S, ∀ z ∈ S, (p t).val (c a) ≤ (p z).val (c a) := by
  let f : T ⊕ I → I := Sum.elim c id
  obtain ⟨X,⟨v,hv,hr⟩,hh⟩ := Orders.real_exists (s := grid p) (f := f) (fun _ => rfl)
  let S := univ.filter fun t : T => Sum.inl t ∈ X
  refine ⟨S,?_,fun t => ?_⟩
  · cases v with
    | inl v => exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    | inr i => exact (hr i rfl).elim
  obtain ⟨i,⟨x,hx,hx',rfl⟩,hi⟩ := hh (Sum.inl t) (fun _ => by simp [grid])
  cases x with
  | inr i => exact (hx' i rfl).elim
  | inl a =>
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hx⟩,fun z hz =>
      Prod.Lex.monotone_fst _ _ (hi (Sum.inl z) (mem_filter.mp hz).2)⟩

end LogRank.Brouwer
