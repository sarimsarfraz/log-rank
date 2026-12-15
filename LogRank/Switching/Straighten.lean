module
public import LogRank.Switching.Spec
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness and algebraic irreducibility of the polynomial graphs

An explicit polynomial involution of the ambient space straightens
each graph into a coordinate subspace. It is smooth with smooth inverse.
For irreducibility, join any two points by a polynomial curve using
the straightened coordinates and test a product of equations on it.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open scoped Classical ContDiff

variable {ι : Type} [Fintype ι]

def Algebraic (V : (ι → ℝ) → Prop) : Prop :=
  ∃ S : Set (MvPolynomial ι ℝ), ∀ a, V a ↔ ∀ p ∈ S, MvPolynomial.eval a p = 0

def AlgebraicallyIrreducible (V : (ι → ℝ) → Prop) : Prop :=
  Algebraic V ∧ (∃ a, V a) ∧ ∀ A B, Algebraic A → Algebraic B →
    (∀ a, V a → A a ∨ B a) → (∀ a, V a → A a) ∨ (∀ a, V a → B a)

/-- Both directions of the coordinate change are the same polynomial map. -/
structure Straightens (V : (ι → ℝ) → Prop) (J : Set ι) where
  F : (ι → ℝ) → (ι → ℝ)
  involutive : Function.Involutive F
  smooth : ContDiff ℝ ∞ F
  polynomial : ∀ i, ∃ p : MvPolynomial ι ℝ, ∀ a, MvPolynomial.eval a p = F a i
  plane : ∀ a, V a ↔ ∀ i ∈ J, F a i = 0

namespace Straightens
variable {V : (ι → ℝ) → Prop} {J : Set ι}

theorem algebraic (D : Straightens V J) : Algebraic V := by
  choose p hp using D.polynomial
  refine ⟨p '' J,fun a => ?_⟩
  simp only [D.plane,Set.forall_mem_image,hp]

def subst (p : ι → Polynomial ℝ) : MvPolynomial ι ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C p

def along (p : ι → Polynomial ℝ) (t : ℝ) (i : ι) := Polynomial.eval t (p i)

omit [Fintype ι] in
lemma eval_subst (p : ι → Polynomial ℝ) (t : ℝ) (q : MvPolynomial ι ℝ) :
    Polynomial.eval t (subst p q) = MvPolynomial.eval (along p t) q := by
  have hh : (Polynomial.evalRingHom t).comp (subst p) = MvPolynomial.eval (along p t) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,subst,MvPolynomial.eval₂Hom_C,MvPolynomial.eval_C]
      exact Polynomial.eval_C
    intro i
    rw [RingHom.comp_apply,MvPolynomial.eval_X]
    change Polynomial.eval t (MvPolynomial.eval₂ Polynomial.C p (MvPolynomial.X i)) = _
    rw [MvPolynomial.eval₂_X]
    rfl
  exact DFunLike.congr_fun hh q

lemma curve (D : Straightens V J) {a b : ι → ℝ} (ha : V a) (hb : V b) :
    ∃ p : ι → Polynomial ℝ, along p 0 = a ∧ along p 1 = b ∧ ∀ t, V (along p t) := by
  choose q hq using D.polynomial
  let g (i : ι) := Polynomial.C (D.F a i) +
    Polynomial.X * Polynomial.C (D.F b i - D.F a i)
  let p (i : ι) := subst g (q i)
  have he (t) : along p t = D.F (along g t) := by
    funext i
    exact (eval_subst _ _ _).trans (hq i _)
  have h0 : along g 0 = D.F a := by funext i; simp [along,g]
  have h1 : along g 1 = D.F b := by funext i; simp [along,g]
  refine ⟨p,by rw [he,h0,D.involutive],by rw [he,h1,D.involutive],?_⟩
  intro t
  rw [he,D.plane,D.involutive]
  intro i hi
  simp [along,g,(D.plane a).mp ha i hi,(D.plane b).mp hb i hi]

theorem prime (D : Straightens V J) (p q : MvPolynomial ι ℝ)
    (h : ∀ a, V a → MvPolynomial.eval a (p*q) = 0) :
    (∀ a, V a → MvPolynomial.eval a p = 0) ∨ (∀ a, V a → MvPolynomial.eval a q = 0) := by
  by_contra! hn
  obtain ⟨⟨a,ha,hp⟩,b,hb,hq⟩ := hn
  obtain ⟨g,h0,h1,hg⟩ := D.curve ha hb
  have he : subst g (p*q) = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_subst,h _ (hg _),Polynomial.eval_zero]
  rw [map_mul,mul_eq_zero] at he
  rcases he with he|he
  · exact hp (by rw [← h0,← eval_subst,he,Polynomial.eval_zero])
  exact hq (by rw [← h1,← eval_subst,he,Polynomial.eval_zero])

theorem irreducible (D : Straightens V J) : AlgebraicallyIrreducible V := by
  refine ⟨D.algebraic,⟨D.F 0,?_⟩,?_⟩
  · rw [D.plane,D.involutive]
    exact fun _ _ => rfl
  intro A B hA hB h
  obtain ⟨S,hS⟩ := hA
  obtain ⟨T,hT⟩ := hB
  by_contra! hn
  obtain ⟨⟨a,ha,hna⟩,b,hb,hnb⟩ := hn
  rw [hS] at hna
  rw [hT] at hnb
  push Not at hna hnb
  obtain ⟨p,hp,hpa⟩ := hna
  obtain ⟨q,hq,hqb⟩ := hnb
  have hh : ∀ x, V x → MvPolynomial.eval x (p*q) = 0 := by
    intro x hx
    rw [map_mul,mul_eq_zero]
    exact (h x hx).imp (fun u => (hS x).mp u p hp) (fun u => (hT x).mp u q hq)
  exact (D.prime p q hh).elim (fun h => hpa (h a ha)) (fun h => hqb (h b hb))

end Straightens
end LogRank.Switching
