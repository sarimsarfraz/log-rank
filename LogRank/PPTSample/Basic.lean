module
public import LogRank.PPTSites.Permutations

/-!
# Sampling ordered sites by uniform permutations
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Sample
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X : Type} {R S : X → Type}

abbrev Picks (R S : X → Type) := ∀ j, R j ↪ S j
abbrev Bits (R : X → Type) := ∀ j, R j → Bool
abbrev Twins (S : X → Type) := fun j => S j ⊕ S j

def side {A : Type} (x : A) (b : Bool) : A ⊕ A :=
  if b then Sum.inr x else Sum.inl x

lemma side_eq {A : Type} (x y : A) (a b : Bool) : side x a = side y b ↔ x = y ∧ a = b := by
  cases a <;> cases b <;> simp [side]

def tag (e : Picks R S) (b : Bits R) : Picks R (Twins S) :=
  fun j => ⟨fun i => side (e j i) (b j i), fun _ _ h => (e j).injective ((side_eq _ _ _ _).mp h).1⟩

lemma tag_apply (e : Picks R S) (b : Bits R) (j : X) (i : R j) :
    tag e b j i = if b j i then Sum.inr (e j i) else Sum.inl (e j i) := rfl

lemma tag_injective : Function.Injective (fun p : Picks R S × Bits R => tag p.1 p.2) := by
  intro p q h
  have he (j : X) (i : R j) : p.1 j i = q.1 j i ∧ p.2 j i = q.2 j i :=
    (side_eq _ _ _ _).mp (congrArg (fun e : Picks R (Twins S) => e j i) h)
  exact Prod.ext (funext fun j => Function.Embedding.ext fun i => (he j i).1)
    (funext fun j => funext fun i => (he j i).2)

def permute (σ : Sites.Perms S) (e : Picks R S) : Picks R S :=
  fun j => (e j).trans (σ j).toEmbedding

lemma permute_apply (σ : Sites.Perms S) (e : Picks R S) (j : X) (i : R j) :
    permute σ e j i = σ j (e j i) := rfl

def relabel (σ : Sites.Perms S) : Equiv.Perm (Picks R S) where
  toFun := permute σ
  invFun := permute (fun j => (σ j).symm)
  left_inv := fun e => funext fun j => Function.Embedding.ext fun i =>
    (σ j).symm_apply_apply (e j i)
  right_inv := fun e => funext fun j => Function.Embedding.ext fun i =>
    (σ j).apply_symm_apply (e j i)

variable [Fintype X] [DecidableEq X]
    [∀ j, Fintype (R j)]
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

/-- The given injection only witnesses that this finite set is nonempty. -/
def draws (e : Picks R S) := @equiprobable (Picks R S) _ ⟨e⟩

omit [∀ j, DecidableEq (S j)] in
lemma draws_E (e : Picks R S) (F : Picks R S → ℝ) :
    (draws e).E F = (1/(Fintype.card (Picks R S):ℝ))*∑ a, F a :=
  @equiprobable_E _ _ ⟨e⟩ _

lemma fixed (e a : Picks R S) (F : Picks R S → ℝ) :
    (equiprobable (Sites.Perms S)).E (fun σ => F (permute σ e)) =
    (equiprobable (Sites.Perms S)).E (fun σ => F (permute σ a)) := by
  choose τ hτ using fun j =>
    Equiv.Perm.exists_extending_pair (e j) (a j) (e j).injective (a j).injective
  rw [equiprobable_E,equiprobable_E,← Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ => F (permute σ e))]
  congr 1
  refine sum_congr rfl fun σ _ => congrArg F (funext fun j => Function.Embedding.ext fun i => ?_)
  exact congrArg (σ j) (hτ j i)

theorem permutation (e : Picks R S) (F : Picks R S → ℝ) :
    (equiprobable (Sites.Perms S)).E (fun σ => F (permute σ e)) = (draws e).E F := by
  have h (σ : Sites.Perms S) : (draws e).E (fun a => F (permute σ a)) = (draws e).E F := by
    rw [draws_E,draws_E]
    exact congrArg (_ * ·) (Equiv.sum_comp (relabel σ) F)
  calc
    _ = (draws e).E (fun a => (equiprobable (Sites.Perms S)).E (fun σ => F (permute σ a))) := by
      simp_rw [← fixed e _ F]
      rw [Law.E_const]
    _ = _ := by
      rw [Law.E_comm]
      simp only [h,Law.E_const]

theorem permutation_symm (e : Picks R S) (F : Picks R S → ℝ) :
    (equiprobable (Sites.Perms S)).E (fun σ => F (permute (fun j => (σ j).symm) e)) =
    (draws e).E F := by
  rw [← permutation, equiprobable_E,equiprobable_E]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.inv (Sites.Perms S)) (fun σ => F (permute σ e)))

end LogRank.PPT.Sample
