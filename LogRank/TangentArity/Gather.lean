module
public import LogRank.TangentArity.Marginal

/-!
# Gathering the designated positions into factors

Each factor has the same index type. Its first coordinate is a low slot.
One factor also carries the free slots. All the others carry the same
fixed coordinate in the auxiliary space.
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}

def number (T : Finset A) : Fin T.card ≃ T :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm

def leftIndex (T R : Finset A) (i : Fin T.card) : ↥(T ∪ R) :=
  ⟨(number T i).val,mem_union_left _ (number T i).property⟩

def rightIndex (T R : Finset A) (i : R) : ↥(T ∪ R) :=
  ⟨i.val,mem_union_right _ i.property⟩

def gather (u₀ : I) (i₀ : Fin T.card) (R : Finset A)
    (a : Words I (T ∪ R)) (i : Fin T.card) : I × Words I R :=
  (a (leftIndex T R i),if i = i₀ then a ∘ rightIndex T R else fun _ => u₀)

omit [Fintype A] [Fintype I] [DecidableEq I] in
lemma gather_inj (u₀ : I) (i₀ : Fin T.card) (R : Finset A) :
    Function.Injective (gather (T:=T) u₀ i₀ R) := by
  intro a b h
  funext l
  rcases mem_union.mp l.property with ht|hr
  · obtain ⟨i,hi⟩ := (number T).surjective ⟨l.val,ht⟩
    have hi' : leftIndex T R i = l := Subtype.ext (congrArg (fun x : T => x.val) hi)
    rw [← hi']
    exact congrArg Prod.fst (congrFun h i)
  have he := congrArg Prod.snd (congrFun h i₀)
  simp only [gather,ite_true] at he
  exact congrFun he ⟨l.val,hr⟩

omit [Fintype I] [DecidableEq I] in
lemma gather_safe (h : Disjoint T R) (u₀ : I) (i₀ i : Fin T.card) :
    Safe (T ∪ R) (gather (T:=T) u₀ i₀ R) i (number T i).val := by
  refine ⟨fun _ => rfl,fun a b hab => ?_⟩
  have hr : (cutWords I (T∪R) a).1 ∘ rightIndex T R =
      (cutWords I (T∪R) b).1 ∘ rightIndex T R := by
    funext l
    exact hab l.val (fun he => disjoint_left.mp h (number T i).property (he ▸ l.property))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [record,gather,hr]
  · funext l
    refine Prod.ext ?_ ?_
    · exact hab (number T l.val).val (fun he => l.property
        ((number T).injective (Subtype.ext he)))
    simp only [record,gather,hr]
  funext l
  exact hab l.val (fun he => (mem_compl.mp l.property)
    (he.symm ▸ mem_union_left _ (number T i).property))

omit [DecidableEq I] in
lemma gather_card (h : Disjoint T R) (ht : 1 ≤ T.card) (hi : 0 < Fintype.card I) :
    Fintype.card (I × Words I R) ≤ Fintype.card I ^ Fintype.card A := by
  have he := card_le_univ (T ∪ R)
  rw [card_union_of_disjoint h] at he
  rw [Fintype.card_prod,word_card,← pow_succ']
  exact Nat.pow_le_pow_right hi (by omega)



def attach (u₀ : I) {t : ℕ} (i₀ : Fin t) (w : Words I R → ℂ) (i : Fin t) :
    Words I R → ℂ :=
  if i = i₀ then w else lift (axis (fun _ => u₀))

omit [Fintype A] in
lemma attach_unit (u₀ : I) {t : ℕ} (i₀ i : Fin t) {w : Words I R → ℂ} (hw : cnorm w ≤ 1) :
    cnorm (attach u₀ i₀ w i) ≤ 1 := by
  unfold attach
  split
  · exact hw
  rw [cnorm_lift,axis_unit]

omit [Fintype I] in
lemma gather_pair (u₀ : I) (i₀ : Fin T.card) (z : I → ℂ) (w : Words I R → ℂ)
    (a : A → I) :
    product (fun i => pair z (attach u₀ i₀ w i))
        (gather (T:=T) u₀ i₀ R ((cutWords I (T∪R) a).1)) =
      (∏ j ∈ T, z (a j)) * w (fun i => a i.val) := by
  rw [product]
  simp only [pair,gather,prod_mul_distrib]
  congr 1
  · refine Eq.trans (b:=∏ j : T, z (a j.val)) ?_ (prod_coe_sort T (fun j => z (a j)))
    exact Equiv.prod_comp (number T) (fun j : T => z (a j.val))
  rw [prod_eq_single i₀]
  · simp only [attach,ite_true]
    rfl
  · intro i _ hi
    simp [attach,hi,lift,axis]
  · simp

end LogRank.TangentArity.Cut
