module
public import LogRank.MixedAnd.PrivateDegree.Hitting

/-!
# A hitting protocol from covers alone

Replace each test by its individual witness rectangles, with the same
labels. Each new test has rank at most one. Separation prevents a
matching from using more than one witness of any original test.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree.Tests
open Finset MixedAnd TwoThirds
open scoped Classical

variable {X Y I A : Type} (D : Tests I A X Y)
  {U : Finset X} {V : Finset Y} {l d u v : ℕ}

def Covers (v : ℕ) := ∀ a ∈ D.K, ∃ W : Finset (Rect X Y), W.card ≤ 2^v ∧
  ∀ x y, D.g a x y ≠ 0 ↔ ∃ r ∈ W, inside r x y

private def project (R : Finset A) (W : A → Finset (Rect X Y)) :=
  R.biUnion fun a => (W a).image fun r => (a,r)

private lemma mem_project {R : Finset A} {W : A → Finset (Rect X Y)}
    {t : A × Rect X Y} : t ∈ project R W ↔ t.1 ∈ R ∧ t.2 ∈ W t.1 := by
  obtain ⟨a,r⟩ := t
  simp [project]

private def indicator (U : Finset X) (x : X) : ℝ := if x ∈ U then 1 else 0

private def expand (W : A → Finset (Rect X Y)) : Tests I (A × Rect X Y) X Y where
  K := project D.K W
  L t := D.L t.1
  g t x y := indicator t.2.1 x * indicator t.2.2 y
  pos := fun _ ht => D.pos _ (mem_project.mp ht).1

private lemma active (W : A → Finset (Rect X Y)) (t : A × Rect X Y) (x : X) (y : Y) :
    (D.expand W).g t x y ≠ 0 ↔ inside t.2 x y := by
  simp [expand,indicator,inside,and_comm]

/-- A per-test cover by at most 2^v positive rectangles needs no
matrix rank hypothesis. -/
theorem hitting_covers [Fintype I] [Fintype X] [Fintype Y]
    (hd : ∀ a ∈ D.K, (D.L a).card ≤ d) (hk : D.K.card ≤ 2^u)
    (hw : D.Covers v) (hm : D.Matching U V l) :
    Reveals (D.Hit (allowance l d)) U V (6*l^2*(u+v+1)^2) := by
  choose! W hc he using hw
  let E := D.expand W
  have he' (t) (ht : t ∈ E.K) (x : X) (y : Y) (h : E.g t x y ≠ 0) : D.g t.1 x y ≠ 0 := by
    obtain ⟨ha,hr⟩ := mem_project.mp ht
    exact (he _ ha x y).mpr ⟨_,hr,(D.active W t x y).mp h⟩
  have hk' : E.K.card ≤ 2^(u+v) := by
    rw [pow_add]
    refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right _ hk))
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun a ha => card_image_le.trans (hc a ha)
  have hm' : E.Matching U V l := by
    intro x hx y hy B hb hsep hact
    have hi : Set.InjOn (fun t : A × Rect X Y => t.1) B := by
      intro s hs t ht he
      by_contra hn
      obtain ⟨i,hi⟩ := E.pos s (hb hs)
      have eq : E.L s = E.L t := congrArg D.L he
      exact disjoint_left.mp (hsep _ hs _ ht hn) hi (eq ▸ hi)
    rw [← card_image_of_injOn hi]
    refine hm x hx y hy _ ?_ ?_ ?_
    · intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      exact (mem_project.mp (hb ht)).1
    · intro a ha b hb' hn
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hb'
      exact hsep _ hs _ ht (fun he => hn (congrArg Prod.fst he))
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact he' t (hb ht) x y (hact t ht)
  have hw' : E.Witnesses (E.K.image Prod.snd) :=
    fun t ht x y h => ⟨t.2,mem_image_of_mem _ ht,(D.active W t x y).mp h,
      fun x y h' => (D.active W t x y).mpr h'⟩
  have hcard : (E.K.image Prod.snd).card < 2^(u+v+1) :=
    (card_image_le.trans hk').trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hr : ∀ t ∈ E.K, (Matrix.of (E.g t)).rank ≤ 2^0 :=
    fun t _ => (Factors.outer (indicator t.2.1) (indicator t.2.2)).rank_le
  obtain ⟨g,hg,hg'⟩ := E.hitting (d := d) (fun _ ht => hd _ (mem_project.mp ht).1)
    hk' hr hw' hcard hm'
  rw [pow_two (u+v+1),← Nat.mul_assoc]
  refine ⟨_,hg,fun x hx y hy => ?_⟩
  obtain ⟨hb,hh⟩ := hg' x hx y hy
  refine ⟨hb,fun a ha h => ?_⟩
  obtain ⟨r,hr,hi⟩ := (he a ha x y).mp h
  exact hh (a,r) (mem_project.mpr ⟨ha,hr⟩) ((D.active W (a,r) x y).mpr hi)

end LogRank.PrivateDegree.Tests
