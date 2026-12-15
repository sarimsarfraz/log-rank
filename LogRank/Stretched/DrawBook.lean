module
public import LogRank.Stretched.Strong

/-!
# Catalog from the equal-sum coupling

We tune the list on one output coordinate. Output exchangeability
will transfer its success probability to every coordinate.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω B G I : Type} [Fintype Ω] [Fintype G]

theorem choices_pos (μ : Law Ω) (F : Ω → B) (Z : Ω → G) (t : ℝ) (b : B) {a : G}
    (ha : a ∈ choices μ F Z t b) : 0 < μ.push Z a := by
  have h := (exp_pos _).trans_le (mem_filter.mp ha).2
  obtain ⟨x,hx,rfl⟩ := (push_pos_iff _ _ _).mp h
  apply (push_pos_iff _ _ _).mpr
  refine ⟨x,?_,rfl⟩
  by_cases h' : 0 < μ.prob fun y => F y = b
  · exact ((μ.condition_pos_iff _ h' x).mp hx).1
  rwa [condition,dite_eq_right h'] at hx

theorem choices_const (μ : Law Ω) (F : Ω → B) (Z : Ω → G) (t : ℝ) (b : B)
    (he : ∀ x, F x = b) (hm : ∀ a, μ.push Z a < exp (-t)) :
    choices μ F Z t b = ∅ := by
  have hp : μ.prob (fun x => F x = b) = 1 := by simp [prob,he,μ.total]
  have hμ : μ.condition (fun x => F x = b) = μ := by
    ext x
    rw [condition_apply _ _ (by rw [hp]; norm_num),ite_eq_left (he x),hp,div_one]
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hh := (mem_filter.mp ha).2
  rw [hμ] at hh
  exact (hm a).not_ge hh

variable [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

def pages (η : Law G) (L : ℝ) (j : I) (s : Finset I) (x : I → G) : Finset G :=
  choices (Rows.draw η I) (view Prod.fst s) (fun t => t.2 j) L (fun i => x i)

def book (h : Scale d D (Fintype.card I) K L)
    (hm : ∀ a, η a ≤ 1/K) (j : I) : Catalog η I L where
  entry := pages η L j
  depends s x y he := by
    have hh : (fun i : s => x i) = (fun i : s => y i) := funext fun i => he i i.property
    rw [pages,pages,hh]
  card _ _ := choices_card _ _ _ _ _
  positive s x a ha := by
    rw [← coord_law (Rows.coupling η I).right j]
    exact choices_pos _ _ _ _ _ ha
  chance s a := by
    rw [← (Rows.coupling η I).left, prob_push]
    have h := choices_prob (Rows.draw η I) (view Prod.fst s) (fun t => t.2 j) L a
    rw [coord_law (Rows.coupling η I).right] at h
    exact h
  empty x := by
    unfold pages
    apply choices_const
    · intro t
      funext i
      exact False.elim ((notMem_empty _) i.property)
    intro a
    rw [coord_law (Rows.coupling η I).right]
    exact (hm a).trans_lt (h.atom.trans_lt (exp_lt_exp.mpr (by linarith only [h.L1])))

theorem erase_weak (he : EraseLaw η I) (K : ℝ) (i j : I)
    {t : (I → G) × (I → G)} (ht : 0 < Rows.draw η I t) :
    weak (Rows.draw η I) Prod.fst (fun y => y.2 j) K i t ↔ i ∉ Rows.J η K t.1 (t.2 j) := by
  simp only [weak,he i j t ht,Rows.J,mem_filter,mem_univ,true_and,not_lt]

theorem pages_miss (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : WeakBound η K d) (he : EraseLaw η I)
    (j : I) (s : Finset I) :
    (Rows.draw η I).prob (fun t =>
      Rows.J η K t.1 (t.2 j) = s ∧ t.2 j ∉ pages η L j s t.1) ≤ 2 * exp (-L/2) := by
  refine le_trans ?_ (tail_view h (Rows.coupling η I) hs hb le_rfl
    (by linarith only [h.L1]) s j)
  refine prob_mono_on _ fun t ht hx => ⟨fun i hi => (erase_weak he K i j ht).mpr
    (by rw [hx.1]; exact hi), ?_⟩
  exact lt_of_not_ge (mt (mem_choices (Rows.draw η I) (view Prod.fst s) (fun y => y.2 j) L t (t.2 j)).mpr hx.2)

end LogRank.Stretched
