module
public import LogRank.MixedAnd.PrivateDegree.Selector
public import LogRank.MixedAnd.PrivateDegree.Play

/-!
# Representative sets for active labels

Choose a row basis after multiplying each test by its disjointness
selector. A small hitting set for the basis automatically works for
every original test. For signed differences with a common baseline,
the test span is contained in the original slice span.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset Fractional TwoThirds
open scoped Classical

variable {I X Y A : Type} [Fintype I] [Fintype X] [Fintype Y] {d b c C : ℕ}

namespace Tests

variable (D : Tests I A X Y)

def width := Module.finrank ℝ (Submodule.span ℝ
  (Set.range fun a : D.K => fun z : X × Y => D.g a z.1 z.2))

theorem representatives (hd : ∀ a ∈ D.K, (D.L a).card ≤ d) (p : ℕ) :
    ∃ E ⊆ D.K, E.card ≤ D.width * slots d p ∧
      ∀ x y (J : Finset I), J.card ≤ p →
        (∀ a ∈ E, D.g a x y ≠ 0 → ¬Disjoint (D.L a) J) →
        ∀ a ∈ D.K, D.g a x y ≠ 0 → ¬Disjoint (D.L a) J := by
  obtain ⟨χ,hχ,hdis⟩ := selector D.K D.L D.pos hd p
  let M := Matrix.of fun a (z : (X × Y) × Finset I) => D.g a z.1.1 z.1.2 * χ a z.2
  obtain ⟨E,he,hcard,hspan⟩ := basis_exists M D.K univ
  refine ⟨E,he,?_,?_⟩
  · rw [hcard]
    have hrow : Factors (fun a : D.K => fun z : X × Y => D.g a z.1 z.2) D.width := by
      have h := Factors.full (fun a : D.K => fun z : X × Y => D.g a z.1 z.2)
      rw [Matrix.rank_eq_finrank_span_row] at h
      exact h
    let S : Finset ((X × Y) × Finset I) := univ
    exact ((hrow.restrict id (fun z : S => z.val.1)).mul
      (hχ.restrict (fun a : D.K => a.val) (fun z : S => z.val.2))).rank_le
  intro x y J hj hhit a ha hg hmiss
  obtain ⟨w,hw⟩ := hspan a ha
  have hn : M a ((x,y),J) ≠ 0 := mul_ne_zero hg ((hdis a ha J hj).mpr hmiss)
  refine hn ((hw _ (mem_univ _)).trans (sum_eq_zero fun t ht => ?_))
  change w t * (D.g t x y * χ t J) = 0
  by_cases h : D.g t x y = 0
  · simp [h]
  have hz := not_ne_iff.mp (mt (hdis t (he ht) J hj).mp (hhit t ht h))
  simp [hz]

end Tests

variable [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  {F : (∀ i, T i) → X → Y → Bool} {a : X → Y → ∀ i, T i}

lemma width_le {K : Finset (∀ i, T i)} {z : ∀ i, T i} {R : Finset I}
    (hK : K ⊆ near z R b) : (tests F hK).width ≤ jointWidth F := by
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨t,rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self t.val))
    (Submodule.subset_span (Set.mem_range_self z))

lemma reduced_span (F : (∀ i, T i) → X → Y → Bool) (b : ℕ) :
    Reduced F b (spanBits (jointWidth F) b) := by
  intro z R
  have hK : near z R b ⊆ near z R b := Subset.rfl
  let D := tests F hK
  obtain ⟨E,he,hc,hhit⟩ := D.representatives
    (d := b) (fun _ ht => (near_spec ht).2.2) (allowance b b)
  refine ⟨E,he,hc.trans ?_,?_⟩
  · rw [spanBits,pow_add,Nat.mul_comm b,pow_mul]
    refine Nat.mul_le_mul ((width_le hK).trans ?_) ?_
    · exact (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    exact (min_le_right ..).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  intro x y J hj h t ht hn
  exact hhit x y J hj (fun i hi hh => h i hi ((minus_ne ..).mp hh))
    t ht ((minus_ne ..).mpr hn)

/-- A dimension bound independent of the number of coordinates and
the sizes of their alphabets. -/
theorem private_sensitive_span (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hF : ∀ t, Protocol (F t) C) (hb : ∀ x y, BS (fun t => F t x y) b) :
    Protocol (fun x y => F (a x y) x y) (cost b C c (spanBits (jointWidth F) b)) :=
  evaluate ha hF hb (reduced_span F b)

end LogRank.PrivateDegree
