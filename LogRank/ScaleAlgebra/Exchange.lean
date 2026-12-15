module

public import LogRank.ScaleAlgebra.Pad

/-!
# Permuting two copies and exchanging a subset of slots
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W : Type}

/-- Independent permutations of the two copies. -/
def parallel (p : Equiv.Perm A × Equiv.Perm B) : Equiv.Perm (A ⊕ B) :=
  p.1.sumCongr p.2

lemma parallel_left (p : Equiv.Perm A × Equiv.Perm B) (i : A) :
    parallel p (.inl i) = .inl (p.1 i) := rfl

lemma parallel_right (p : Equiv.Perm A × Equiv.Perm B) (i : B) :
    parallel p (.inr i) = .inr (p.2 i) := rfl

lemma parallel_injective :
    Function.Injective (parallel (A := A) (B := B)) := by
  intro p q h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact Sum.inl.inj (congrArg (fun σ : Equiv.Perm (A ⊕ B) => σ (.inl i)) h)
  apply Equiv.ext
  intro i
  exact Sum.inr.inj (congrArg (fun σ : Equiv.Perm (A ⊕ B) => σ (.inr i)) h)

variable [DecidableEq A]

/-- Leave the slots of `S` alone and exchange corresponding slots of its complement. -/
def exchange (S : Finset A) : Equiv.Perm (A ⊕ A) :=
  let f := Sum.elim (fun i => if i ∈ S then Sum.inl i else Sum.inr i)
    (fun i => if i ∈ S then Sum.inr i else Sum.inl i)
  have h : Function.Involutive f := by
    rintro (i|i) <;> by_cases h : i ∈ S <;> simp [f,h]
  ⟨f,f,h,h⟩

lemma exchange_left (S : Finset A) (i : A) :
    exchange S (.inl i) = if i ∈ S then Sum.inl i else Sum.inr i := rfl

lemma exchange_right (S : Finset A) (i : A) :
    exchange S (.inr i) = if i ∈ S then Sum.inr i else Sum.inl i := rfl

lemma exchange_exchange (S : Finset A) (i : A ⊕ A) : exchange S (exchange S i) = i :=
  (exchange S).left_inv i

variable [Fintype A]

omit [DecidableEq A] in
lemma parallel_of_sides (σ : Equiv.Perm (A ⊕ A)) (h : ∀ i, (σ i).isLeft = i.isLeft) :
    ∃ p : Equiv.Perm A × Equiv.Perm A, σ = parallel p := by
  let l := fun i => Sum.elim id id (σ (.inl i))
  let r := fun i => Sum.elim id id (σ (.inr i))
  have hl (i : A) : σ (.inl i) = .inl (l i) := by
    have hh := h (.inl i)
    unfold l
    cases e : σ (.inl i) <;> simp [e] at hh ⊢
  have hr (i : A) : σ (.inr i) = .inr (r i) := by
    have hh := h (.inr i)
    unfold r
    cases e : σ (.inr i) <;> simp [e] at hh ⊢
  have il : Function.Injective l := by
    intro i j hij
    exact Sum.inl.inj (σ.injective ((hl i).trans ((congrArg _ hij).trans (hl j).symm)))
  have ir : Function.Injective r := by
    intro i j hij
    exact Sum.inr.inj (σ.injective ((hr i).trans ((congrArg _ hij).trans (hr j).symm)))
  refine ⟨(Equiv.ofBijective l (Finite.injective_iff_bijective.mp il),
    Equiv.ofBijective r (Finite.injective_iff_bijective.mp ir)),?_⟩
  apply Equiv.ext
  rintro (i|i)
  · exact hl i
  · exact hr i

omit [DecidableEq A] in
lemma align_sides (σ : Equiv.Perm (A ⊕ A)) :
    ∃ τ : Equiv.Perm A, ∀ i, (σ (.inr (τ i))).isLeft = !(σ (.inl i)).isLeft := by
  let x (i : A) := (σ (.inl i)).isLeft
  let y (i : A) := (σ (.inr i)).isLeft
  suffices ∃ τ : Equiv.Perm A, y ∘ τ = (fun i => !(x i)) from by
    obtain ⟨τ,hτ⟩ := this
    exact ⟨τ,congrFun hτ⟩
  apply perm_of_count
  intro q
  have hs := Equiv.sum_comp σ (fun i => q i.isLeft)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hs
  apply Nat.add_left_cancel (n := ∑ i, q (x i))
  rw [show ∑ i, q (x i) + ∑ i, q (y i) = _ from hs]
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases x i <;> simp [add_comm]

/-- Normal form for a permutation of two copies, up to independent permutations
of the original and the resulting copies. -/
theorem exchange_normal (σ : Equiv.Perm (A ⊕ A)) :
    ∃ (S : Finset A) (p q : Equiv.Perm A × Equiv.Perm A),
      σ * parallel p = parallel q * exchange S := by
  obtain ⟨τ,hτ⟩ := align_sides σ
  let S := univ.filter fun i : A => (σ (.inl i)).isLeft
  let p : Equiv.Perm A × Equiv.Perm A := (1,τ)
  let ρ := σ * parallel p * exchange S
  have hr (x : A ⊕ A) : (ρ x).isLeft = x.isLeft := by
    rcases x with i|i <;> by_cases h : (σ (.inl i)).isLeft <;>
      simp [ρ,p,exchange_left,exchange_right,S,h,parallel_left,parallel_right,hτ]
  obtain ⟨q,hq⟩ := parallel_of_sides ρ hr
  refine ⟨S,p,q,?_⟩
  rw [← hq]
  apply Equiv.ext
  intro i
  unfold ρ
  rw [Equiv.Perm.mul_apply _ (exchange S),Equiv.Perm.mul_apply _ (exchange S),
    exchange_exchange]

end LogRank.ScaleAlgebra
