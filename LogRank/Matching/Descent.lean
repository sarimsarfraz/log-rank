module
public import LogRank.Matching.Move
public import Mathlib.Analysis.Convex.Hull

/-! From one matching in each active face to a convex decomposition and forced edges. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

variable [Fintype E] {G : Network V E} {M R : Finset E} {S T : Finset V} {x y : E → ℝ}

structure Good (G : Network V E) (x : E → ℝ) (M : Finset E) : Prop where
  perfect : IsPerfect G M
  respects : Respects G x (vec M)

def Every (G : Network V E) := ∀ x, Admissible G x → ∃ M, Good G x M

lemma admissible_convex (G : Network V E) : Convex ℝ {x | Admissible G x} := by
  intro x hx y hy a b ha hb hab
  change Admissible G x at hx
  change Admissible G y at hy
  refine ⟨fun e => add_nonneg (mul_nonneg ha (hx.nonneg e)) (mul_nonneg hb (hy.nonneg e)),
    fun v => ?_,fun S hs => ?_⟩
  · simp [sum_add_distrib,← mul_sum,hx.degree,hy.degree,hab]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
  linarith only [hab,mul_le_mul_of_nonneg_left (hx.odd S hs) ha,
    mul_le_mul_of_nonneg_left (hy.odd S hs) hb]

lemma admissible_of_mem (hx : x ∈ convexHull ℝ (points G)) : Admissible G x := by
  apply convexHull_min _ (admissible_convex G) hx
  rintro _ ⟨M,hM,rfl⟩
  exact hM.admissible

lemma edge_exists (G : Network V E) (e : E) : ∃ v, e ∈ incident G v := by
  have hh : 0 < (G.ends e).card := (G.two e).symm ▸ (by decide : 0 < 2)
  obtain ⟨v,hv⟩ := card_pos.mp hh
  exact ⟨v,mem_incident.mpr hv⟩

lemma Admissible.rigid (hx : Admissible G x) (hy : Admissible G y)
    (h : ∀ e, y e ≤ x e) : x = y := by
  funext e
  by_contra he
  obtain ⟨v,hv⟩ := edge_exists G e
  have hs := sum_lt_sum (s := incident G v) (fun j _ => h j)
    ⟨e,hv,(h e).lt_of_ne (Ne.symm he)⟩
  rw [hx.degree,hy.degree] at hs
  exact lt_irrefl _ hs

lemma Good.positive {e : E} (hg : Good G x M) (hx : Admissible G x) (he : e ∈ M) :
    0 < x e := by
  apply (hx.nonneg e).lt_of_ne
  intro h
  have hh : vec M e = 0 := hg.respects (.inl e) h.symm
  simp [vec,he] at hh

lemma Good.tight (hg : Good G x M) (hs : Odd S.card)
    (ht : (∑ e ∈ cut G S, x e) = 1) : (M ∩ cut G S).card = 1 := by
  have h := hg.respects (.inr ⟨S,hs⟩) (sub_eq_zero.mpr ht)
  rw [slack,sub_eq_zero,vec_sum] at h
  exact_mod_cast h

omit [Fintype E] in
lemma convex_reverse {t : ℝ} (ht : 0 < t) {s : Set (E → ℝ)} (hc : Convex ℝ s)
    (hy : y ∈ s) (hz : x + t • (x-y) ∈ s) : x ∈ s := by
  have h : 0 < 1+t := by linarith
  have he : t/(1+t) + 1/(1+t) = 1 := by field_simp; ring
  have hp := hc hy hz (div_nonneg ht.le h.le) (div_nonneg zero_le_one h.le) he
  convert hp using 1
  funext e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  field_simp
  ring

variable [Fintype V]

def free (G : Network V E) (x : E → ℝ) : Finset (Test V E) :=
  univ.filter fun i => slack G x i ≠ 0

theorem descend (hx : Admissible G x) (hg : Good G x M) (hne : x ≠ vec M) :
    ∃ t : ℝ, 0 < t ∧ Admissible G (x+t • (x-vec M)) ∧
      Respects G x (x+t • (x-vec M)) ∧ (free G (x+t • (x-vec M))).card < (free G x).card := by
  have hz := tangent hx hg.perfect.admissible hg.respects
  have hn : ∃ e, x e < vec M e := by
    by_contra! h
    exact hne (hx.rigid hg.perfect.admissible h)
  obtain ⟨e,he⟩ := hn
  obtain ⟨t,ht,hy,i,hi,hj⟩ := first_hit hx hz ⟨.inl e,sub_neg.mpr he⟩
  refine ⟨t,ht,hy,stays hz t,card_lt_card ⟨?_,?_⟩⟩
  · intro j h
    exact mem_filter.mpr ⟨mem_univ _,fun h' => (mem_filter.mp h).2 (stays hz t _ h')⟩
  intro h
  exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,hi.ne'⟩))).2 hj

theorem Every.decompose (hG : Every G) {x : E → ℝ} (hx : Admissible G x) :
    x ∈ convexHull ℝ (points G) ∧ ∀ e, 0 < x e → ∃ M, Good G x M ∧ e ∈ M := by
  obtain ⟨M,hg⟩ := hG x hx
  have hm : vec M ∈ convexHull ℝ (points G) :=
    subset_convexHull ℝ _ ⟨M,hg.perfect,rfl⟩
  by_cases h : x = vec M
  · subst x
    refine ⟨hm,fun e he => ⟨M,hg,?_⟩⟩
    by_contra hn
    simp [vec,hn] at he
  obtain ⟨t,ht,hy,hr,hlt⟩ := descend hx hg h
  obtain ⟨hc,hp⟩ := hG.decompose hy
  refine ⟨convex_reverse ht (convex_convexHull ..) hm hc,fun e he => ?_⟩
  by_cases hj : e ∈ M
  · exact ⟨M,hg,hj⟩
  have hpos : 0 < (x+t • (x-vec M)) e := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,vec,ite_eq_right hj,sub_zero]
    positivity
  obtain ⟨N,hN,hne⟩ := hp e hpos
  exact ⟨N,⟨hN.perfect,hr.trans hN.respects⟩,hne⟩
termination_by (free G x).card

theorem Every.hull (h : Every G) (x : E → ℝ) :
    Admissible G x ↔ x ∈ convexHull ℝ (points G) :=
  ⟨fun hx => (h.decompose hx).1,admissible_of_mem⟩

theorem Every.forced (h : Every G) (hx : Admissible G x) {e : E} (he : 0 < x e) :
    ∃ M, Good G x M ∧ e ∈ M :=
  (h.decompose hx).2 _ he

end LogRank.Matching
