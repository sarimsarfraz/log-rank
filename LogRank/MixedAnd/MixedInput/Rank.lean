module
public import LogRank.MixedAnd.PrivateDegree

/-!
# Fourier support and communication rank for mixed inputs

Choose one privately specified slice witnessing each active frequency.
Project its row and column parameters onto that frequency. The projected
matrix is diagonal, with no zero on its diagonal, even though each row
and each column may come from a different private slice.
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedInput
open Finset Fractional TwoThirds PrivateDegree
open scoped Classical ComplexConjugate

variable {A B X Y G I : Type} {r : ℕ}

private lemma real_rank [Fintype A] [Fintype B] (g : A → B → ℝ)
    (h : Factors (fun a b => (g a b : ℂ)) r) : (Matrix.of g).rank ≤ r := by
  let N := Matrix.of fun a b => (g a b : ℂ)
  obtain ⟨K,_,hc,hs⟩ := basis_exists N univ univ
  have he : Spans (Matrix.of g) univ univ K := by
    intro x hx
    obtain ⟨w,hw⟩ := hs x hx
    refine ⟨fun i => (w i).re,fun y hy => ?_⟩
    simpa [N,Complex.re_sum] using congrArg Complex.re (hw y hy)
  rw [rankOn_univ] at hc
  rw [← rankOn_univ]
  exact he.le_card.trans (hc.le.trans h.rank_le)

variable [AddCommGroup G] [Fintype G]

private lemma transform (f : G → Bool) (s t : AddChar G ℂ) :
    (∑ u, ∑ v, (sign (f (u+v)) : ℂ) * conj (s u) * conj (t v)) =
      if s = t then coeff f s * Fintype.card G * Fintype.card G else 0 := by
  have he (u : G) : (∑ v, (sign (f (u+v)) : ℂ) * conj (s u) * conj (t v)) =
      coeff f t * Fintype.card G * (t u * conj (s u)) := by
    trans ∑ k : AddChar G ℂ, coeff f k * (k u * conj (s u)) * (∑ v, k v * conj (t v))
    · simp_rw [fourier_inversion_full,sum_mul,AddChar.map_add_eq_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    simp_rw [char_orthogonal]
    simp [mul_ite]
    ring
  simp_rw [he]
  rw [← mul_sum,char_orthogonal]
  by_cases h : s = t
  · subst t
    simp
  simp [h,Ne.symm h]

variable [Fintype X] [Fintype Y]

def mixedMatrix (F : A → G → Bool) (a : X → Y → A) :=
  Matrix.of fun (x : G × X) (y : G × Y) => sign (F (a x.2 y.2) (x.1+y.1))

/-- Frequencies witnessed on possibly different actual slices all
contribute to the rank of the same full group-by-private matrix. -/
theorem support_le_rank (F : A → G → Bool) (a : X → Y → A) (S : Finset (AddChar G ℂ))
    (hS : ∀ s ∈ S, ∃ x y, s ∈ support (F (a x y))) :
    S.card ≤ (mixedMatrix F a).rank := by
  choose x y h using fun s : S => hS s s.property
  let d (s : S) := coeff (F (a (x s) (y s))) s * Fintype.card G * Fintype.card G
  have hn (s : S) : d s ≠ 0 := by
    have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact mul_ne_zero (mul_ne_zero (mem_support.mp (h s)) hc) hc
  obtain ⟨J,_,hj,L,R,he⟩ := Factors.full
    (fun (u : G × X) (v : G × Y) => sign (F (a u.2 v.2) (u.1+v.1)))
  have hd : Factors (fun i j => Matrix.diagonal d i j) (mixedMatrix F a).rank := by
    refine ⟨J,inferInstance,hj,
      fun k i => ∑ u : G, (L k (u,x i) : ℂ) * conj (i.val u),
      fun k j => ∑ v : G, (R k (v,y j) : ℂ) * conj (j.val v),fun i j => ?_⟩
    trans ∑ u, ∑ v, (sign (F (a (x i) (y j)) (u+v)) : ℂ) * conj (i.val u) * conj (j.val v)
    · rw [transform]
      by_cases hij : i = j
      · subst j
        simp [d]
      simp [hij,show i.val ≠ j.val from fun h => hij (Subtype.ext h)]
    conv_lhs => rw [sum_comm]
    simp only [sum_mul,mul_sum]
    rw [sum_comm (s := (univ : Finset J))]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm (s := (univ : Finset J))]
    refine sum_congr rfl fun u _ => ?_
    have he' : sign (F (a (x i) (y j)) (u+v)) =
        ∑ k, L k (u,x i) * R k (v,y j) := he (u,x i) (v,y j)
    rw [he',Complex.ofReal_sum,sum_mul,sum_mul]
    exact sum_congr rfl fun k _ => by rw [Complex.ofReal_mul]; ring
  have hdiag : (Matrix.diagonal d).rank = S.card := by
    rw [Matrix.rank_diagonal]
    simp [Fintype.card_subtype,hn]
  exact hdiag.symm.le.trans hd.rank_le

/-- Common support bounds the dimension of the signed public slices.
Private group arguments may be arbitrary functions of their own input. -/
theorem joint_le_support [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
    (F : (∀ i, T i) → G → Bool) (p : X → G) (q : Y → G)
    (S : Finset (AddChar G ℂ)) (h : ∀ t, support (F t) ⊆ S) :
    jointWidth (fun t x y => F t (p x + q y)) ≤ S.card := by
  let M := Matrix.of fun t (z : X × Y) => sign (F t (p z.1 + q z.2))
  have hr : M.rank ≤ S.card := by
    refine real_rank _ ⟨S,inferInstance,(Fintype.card_coe S).le,
      fun s t => coeff (F t) s.val,fun s z => s.val (p z.1 + q z.2),fun t z => ?_⟩
    dsimp only
    rw [fourier_inversion_full]
    rw [sum_coe_sort S (fun s => coeff (F t) s * s (p z.1 + q z.2))]
    exact (sum_subset (subset_univ S) (fun s _ hs => by
      have hz : coeff (F t) s = 0 :=
        not_ne_iff.mp fun hh => hs (h t (mem_support.mpr hh))
      simp [hz])).symm
  rw [Matrix.rank_eq_finrank_span_row] at hr
  exact hr

end LogRank.MixedInput
