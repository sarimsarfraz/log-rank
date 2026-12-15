module

public import LogRank.MultiplicativeWalk.One

/-!
# Adaptive moves from bounded-degree coordinate products
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

variable {χ : I → X → Bool} {W : Submodule ℝ (X → ℝ)}
  {f : X → Y → Bool} {g : X → Bool} {A : Finset X}
  {v : X → ℝ} {t h : ℕ}

lemma coordinate_eq {x y : X} (h : ∀ i, χ i x = χ i y)
    (hv : v ∈ polynomials χ t) : v x = v y := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨L,_,rfl⟩ := hv
    simp [monomial,h]
  | zero => rfl
  | add a b _ _ ha hb => simp [ha,hb]
  | smul r a _ ha => simp [ha]

lemma mul_monomial (hv : v ∈ polynomials χ t) {L : List I} (hl : L.length ≤ h) :
    (fun x => v x * monomial χ L x) ∈ polynomials χ (h+t) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨M,hm,rfl⟩ := hv
    refine Submodule.subset_span ⟨M++L,by rw [List.length_append]; omega,?_⟩
    funext x
    simp [monomial]
  | zero =>
    simpa only [Pi.zero_apply,zero_mul] using! (polynomials χ (h+t)).zero_mem
  | add a b _ _ ha hb =>
    simpa only [Pi.add_apply,add_mul] using! (polynomials χ (h+t)).add_mem ha hb
  | smul r a _ ha =>
    simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using! (polynomials χ (h+t)).smul_mem r ha

/-- Every word in the remaining number of factors is available after
any row restriction. Appending the new factor supplies both witnesses
needed in the smaller space. -/
lemma defend_words
    (he : ∀ x x' : X, (∀ i, χ i x = χ i x') → g x = g x')
    (hp : ∀ L : List I, L.length ≤ h →
      Fits A W (fun x => sign (g x) * monomial χ L x)) :
    Defend χ g h A W := by
  have hf : Fits A W (fun x => sign (g x)) := by
    simpa [monomial] using hp [] (Nat.zero_le h)
  induction h generalizing W A with
  | zero => exact hf
  | succ h ih =>
    refine ⟨hf,fun S hs => ?_⟩
    by_cases hg : Flat S g
    · exact Or.inl hg
    obtain ⟨i,hi,_⟩ := exists_generator (χ := χ) (Q := fun _ => True) hg
      (fun x x' h => he x x' (fun j => h j trivial))
    let U := splitSpace W S (χ i)
    have hp' (L : List I) (hl : L.length ≤ h) :
        Fits S U (fun x => sign (g x) * monomial χ L x) := by
      refine ((hp L (Nat.le_succ_of_le hl)).restrict hs).split ?_
      refine ((hp (i::L) (by simpa using hl)).restrict hs).congr fun x _ => ?_
      simp only [monomial,List.map_cons,List.prod_cons]
      ring
    exact Or.inr ⟨i,hi,U,fun _ h => split_transfer h,ih hp' (by
      simpa [monomial] using hp' [] (Nat.zero_le h))⟩

theorem adaptive_polynomial [Fintype X]
    (hf : ∀ y, (fun x => sign (f x y)) ∈ polynomials χ t) :
    Adaptive χ f (polynomials χ (h+t)) h := by
  intro y
  refine defend_words (fun x x' he => sign_inj (coordinate_eq (v := fun z => sign (f z y)) he (hf y))) ?_
  exact fun L hl => ⟨_,mul_monomial (hf y) hl,fun _ _ => rfl⟩

theorem polynomial_bound : PolynomialBound := by
  obtain ⟨C,hC,h⟩ := adaptive_root_bound
  exact ⟨C,hC,fun χ f d k hd hk hv hf =>
    h χ f _ d k hd hk hv (adaptive_polynomial hf)⟩

#print axioms adaptive_polynomial
#print axioms polynomial_bound

end LogRank.MultiplicativeWalk
