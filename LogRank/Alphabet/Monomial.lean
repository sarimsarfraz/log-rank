module
public import LogRank.TwoThirds.Interpolation
public import Mathlib.Data.Sym.Card

/-! Multisets of affine generators suffice for all degree-b products. -/
@[expose] public section
noncomputable section
namespace LogRank.Alphabet
open Finset Matrix Module Real
open scoped Classical

variable {X Y : Type} {ι K : Type*} [Field K] {m n : ℕ}

variable (V : ι → Y → K)

def affine : Option ι → Y → K := fun i => i.elim 1 V

def monomial (s : Sym (Option ι) n) : Y → K :=
  ((s : Multiset (Option ι)).map (affine V)).prod

def space (d : ℕ) : Submodule K (Y → K) :=
  Submodule.span K (Set.range (monomial (n := d) V))

lemma generator_mul (i : Option ι) (f : Y → K) (hf : f ∈ space V n) :
    affine V i * f ∈ space V (n+1) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨s,rfl⟩ := h
    refine Submodule.subset_span ⟨Sym.cons i s,?_⟩
    simp only [monomial,Sym.coe_cons,Multiset.map_cons,Multiset.prod_cons]
  | zero => rw [mul_zero]; exact zero_mem _
  | add f g _ _ ih jh => rw [mul_add]; exact add_mem ih jh
  | smul a f _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih

lemma increase {f : Y → K} (hf : f ∈ space V n) : f ∈ space V (n+1) := by
  simpa [affine] using generator_mul V none f hf

lemma nested (hm : m ≤ n) : space V m ≤ space V n := by
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ _ _ ih => exact fun _ hf => increase V (ih hf)

lemma one_mem_space (n : ℕ) : (1 : Y → K) ∈ space V n := by
  refine nested V (Nat.zero_le n) (Submodule.subset_span ⟨Sym.nil,?_⟩)
  simp [monomial]

lemma mul_mem {g f : Y → K} (hg : g ∈ Submodule.span K (Set.range V))
    (hf : f ∈ space V n) : g * f ∈ space V (n+1) := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨i,rfl⟩ := h
    exact generator_mul V (some i) f hf
  | zero => rw [zero_mul]; exact zero_mem _
  | add g h _ _ ih jh => rw [add_mul]; exact add_mem ih jh
  | smul a g _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih

lemma shifts {g : Y → K} (hg : g ∈ Submodule.span K (Set.range V)) (T : Finset K) :
    (∏ z ∈ T, (g - z • (1 : Y → K))) ∈ space V T.card := by
  induction T using Finset.induction_on with
  | empty => simpa using one_mem_space V 0
  | @insert z T hz ih =>
    rw [prod_insert hz,card_insert_of_notMem hz,sub_mul,smul_mul_assoc,one_mul]
    exact Submodule.sub_mem _ (mul_mem V hg ih) (Submodule.smul_mem _ _ (increase V ih))

lemma dimension [Fintype ι] (n : ℕ) :
    finrank K (space V n) ≤ Nat.choose (Fintype.card ι + n) n := by
  refine (finrank_range_le_card (R := K) _).trans ?_
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Nat.add_right_comm]
  simp

end LogRank.Alphabet
