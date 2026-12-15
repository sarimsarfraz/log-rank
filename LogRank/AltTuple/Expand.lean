module
public import LogRank.AltTuple.Entry

/-! A matrix-valued expansion into functions of a few marked images. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open GroupEntropy Sections Interaction.Clifford Matrix Subgroup Real
open scoped Matrix ComplexOrder commutatorElement

variable {I : Type} {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

open AltProjective

variable [Fintype I] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype I] in
lemma linearize (β : URep (Product α) ι) {M : Matrix ι ι ℂ} {S : ∀ i, Finset (α i)}
    (h : ∀ g : Product α, Fixes g S → β.mat g * M = M)
    (g g' : Product α) (he : ∀ i x, x ∈ S i → (g i : Perm (α i)) x = (g' i : Perm (α i)) x) :
    β.mat g * M = β.mat g' * M := by
  have h₁ := h _ (fixes_quotient g g' S he)
  conv_rhs => rw [← h₁]
  rw [← Matrix.mul_assoc,← map_mul,mul_inv_cancel_left]

/-- The same set of at most d² summands works for every matrix entry.
Each summand depends only on the images of its own fixed marked points. -/
theorem expand (β : URep (∀ i, alternatingGroup (α i)) ι)
    {m : ℕ} (hm : 10^4*(1+log (Fintype.card ι:ℝ))^2 ≤ (m:ℝ))
    (ha : ∀ i, m ≤ 2*Fintype.card (α i)) :
    ∃ (Y : Type) (_ : Fintype Y) (S : Y → ∀ i, Finset (α i))
      (F : Y → (∀ i, alternatingGroup (α i)) → Matrix ι ι ℂ),
      Fintype.card Y ≤ (Fintype.card ι)^2 ∧
      (∀ y, (∑ i, ((S y i).card:ℝ))*log (m:ℝ) ≤ 40*log (Fintype.card ι:ℝ)) ∧
      (∀ y g h, (∀ i x, x ∈ S y i → (g i : Perm (α i)) x = (h i : Perm (α i)) x) →
        F y g = F y h) ∧ ∀ g, β.mat g = ∑ y, F y g := by
  have hspan := identity_span β hm ha
  obtain ⟨T,hT,hc,hs,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (SmallMatrix β m)
  rw [← hs] at hspan
  obtain ⟨c,_,he⟩ := Submodule.mem_span_finset.mp hspan
  have ht (t : T) : ∃ S : ∀ i, Finset (α i),
      (∑ i, ((S i).card:ℝ))*log (m:ℝ) ≤ 40*log (Fintype.card ι:ℝ) ∧
      ∀ g : Product α, Fixes g S → β.mat g * t.val = t.val := hT t.2
  choose S hcost hfix using ht
  refine ⟨T,inferInstance,S,fun t g => c t.val • (β.mat g * t.val),?_,hcost,?_,?_⟩
  · rw [Fintype.card_coe,hc]
    simpa [Module.finrank_matrix,sq] using (Submodule.span ℂ (SmallMatrix β m)).finrank_le
  · intro t g h he
    exact congrArg (c t.val • ·) (linearize β (hfix t) g h he)
  intro g
  have hh := congrArg (fun M => β.mat g * M) he.symm
  rw [Matrix.mul_one,Matrix.mul_sum] at hh
  rw [hh]
  simp only [Matrix.mul_smul]
  exact (Finset.sum_coe_sort T (fun t => c t • (β.mat g * t))).symm

end LogRank.AltTuple
