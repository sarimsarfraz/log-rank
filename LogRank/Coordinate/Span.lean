module
public import LogRank.Coordinate.Reads
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Adding spaces of translates and pulling functions back along a map. -/
@[expose] public section
noncomputable section
namespace LogRank.Coordinate
open Finset Module Charts
open scoped Classical

variable {G H A B : Type} [Group G] [Group H] {d e M : ℕ}

variable {X Y ι κ : Type} [Fintype X] [Fintype Y]

omit [Fintype X] in
lemma sup_dim (V : X → Space Y) (s : Finset X) :
    finrank ℂ ↥(s.sup V) ≤ ∑ x ∈ s, finrank ℂ (V x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sup_insert,sum_insert ha]
    exact (Nat.le_add_right _ _).trans
      ((Submodule.finrank_sup_add_finrank_inf_eq (V a) (s.sup V)).le.trans
        (Nat.add_le_add_left ih _))

lemma sum_space (V : X → Space Y) (h : ∀ x, finrank ℂ (V x) ≤ d) :
    ∃ W : Space Y, (∀ x, V x ≤ W) ∧ finrank ℂ W ≤ Fintype.card X * d := by
  refine ⟨univ.sup V,fun x => Finset.le_sup (f := V) (mem_univ x),
    (sup_dim V univ).trans ?_⟩
  simpa only [sum_const,card_univ,smul_eq_mul] using
    (sum_le_sum (s := univ) fun x _ => h x)

def pre (p : X → Y) : (Y → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun u := u ∘ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype G]

lemma width_sum (T : X → G → Matrix ι κ ℂ) (ht : ∀ x, Width (T x) d) :
    Width (fun g => ∑ x, T x g) (Fintype.card X * d) := by
  unfold Width at ht
  choose V hV hv using ht
  obtain ⟨W,hw,hW⟩ := sum_space V hv
  refine ⟨W,?_,hW⟩
  intro a i j
  rw [show (fun g => (∑ x, T x (a*g)) i j) = ∑ x, (fun g => T x (a*g) i j) by
    ext g; rw [Matrix.sum_apply,Finset.sum_apply]]
  exact Submodule.sum_mem _ fun x _ => hw x (hV x a i j)

omit [Fintype G] in
lemma width_mono {T : G → Matrix ι κ ℂ} (ht : Width T d) (hd : d ≤ e) : Width T e := by
  obtain ⟨V,hV,hv⟩ := ht
  exact ⟨V,hV,hv.trans hd⟩

end LogRank.Coordinate
