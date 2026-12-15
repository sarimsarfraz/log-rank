module
public import LogRank.MonoidRows.Strong

/-!
# Short lists indexed by the strong input positions

Condition on a specified set of strong positions and regularity.
Whenever this event meets the entropy threshold, a posterior list
retains at least three quarters of its mass. The total probability
of the other events is controlled by counting the possible sets.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem partition_prob {Ω B : Type} [Fintype Ω] (μ : Law Ω)
    (f : Ω → B) (S : Finset B) (P : B → Ω → Prop) :
    (∑ b ∈ S, μ.prob (fun t => f t = b ∧ P b t)) =
      μ.prob (fun t => f t ∈ S ∧ P (f t) t) := by
  simp only [prob_E]
  rw [← E_sum_finset]
  refine μ.E_congr fun t _ => ?_
  by_cases h : f t ∈ S
  · rw [sum_eq_single_of_mem (f t) h]
    · simp [h]
    intro b _ hb
    exact ite_eq_right (fun hh => hb hh.1.symm)
  rw [ite_eq_right (fun hh => h hh.1)]
  apply sum_eq_zero
  intro b hb
  rw [ite_eq_right]
  intro hh
  exact h (hh.1.symm ▸ hb)

def listPrice (d D : ℕ) : ℝ := 4000 * d * log (2*(D:ℝ))

theorem listPrice_bounds {n : ℕ} (h : Scale d D n K L) :
    0 < listPrice d D ∧ listPrice d D ≤ (D:ℝ)^2 / 4 ∧ listPrice d D ≤ log K / 10 := by
  have hp : 0 < log (2*(D:ℝ)) := log_pos (by linarith only [h.D1])
  have hl : listPrice d D ≤ (D:ℝ)^2 / 4 := by
    have he := log_le_sub_one_of_pos (by linarith only [h.D1] : 0 < 2*(D:ℝ))
    unfold listPrice
    have hm := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)
    have hor := congrArg (fun z : ℝ => z * D) h.dD
    linarith only [hm,hor,h.d1,sq_nonneg (D:ℝ)]
  exact ⟨mul_pos (by have := h.d1; positivity) hp,hl,by linarith only [h.hK,hl,h.D3,h.D1,h.D2]⟩

variable (η) (K) (d D) (j : I)

def exactSet (s : Finset I) (t : (I → G) × (I → G)) : Prop :=
  J η K t.1 (t.2 j) = s ∧ good η K d Prod.fst Prod.snd t

def candidates (s : Finset I) (x : I → G) : Finset G :=
  choices ((draw η I).condition (exactSet η K d j s))
    (view Prod.fst s) (fun t => t.2 j) (listPrice d D) (view id s x)

omit [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I] in
theorem view_depends (s : Finset I) (x y : I → G) (he : ∀ i ∈ s, x i = y i) :
    view id s x = view id s y := funext fun i => he _ i.property

theorem candidates_depends (s : Finset I) (x y : I → G) (he : ∀ i ∈ s, x i = y i) :
    candidates η K d D j s x = candidates η K d D j s y := by
  rw [candidates,candidates,view_depends s x y he]

theorem candidates_card (s : Finset I) (x : I → G) :
    ((candidates η K d D j s x).card:ℝ) ≤ exp (listPrice d D) :=
  choices_card _ _ _ _ _

variable {η K d D}

theorem retained_set (h : Scale d D (Fintype.card I) K L)
    (hb : MonoidHeat.ShortBound η K d) (s : Finset I) (hs : s.card ≤ D) :
    3/4 * (draw η I).prob (exactSet η K d j s) ≤
      (draw η I).prob (fun t => exactSet η K d j s t ∧
        t.2 j ∈ candidates η K d D j s t.1) + K ^ (-(1/100:ℝ)) := by
  let μ := draw η I
  let E := exactSet η K d j s
  let hit (t : (I → G) × (I → G)) := t.2 j ∈ candidates η K d D j s t.1
  change 3/4 * μ.prob E ≤ μ.prob (fun t => E t ∧ hit t) + _
  rw [← prob_cond_mul μ E hit]
  by_cases hp : K ^ (-(1/100:ℝ)) ≤ μ.prob E
  · have hn : 1 ≤ D := Nat.one_le_cast.mp h.D1
    have hlog := log_le_log (show 0 < 2 * ((max 1 s.card:ℕ):ℝ) by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (max_le hn hs)) (by norm_num))
    have hw (x) (hx : 0 < μ x) (he : E x) (i : I) (hi : i ∉ s) :
        weak μ Prod.fst (fun t => t.2 j) K i x :=
      (erase_weak K i j hx).mpr (he.1.symm ▸ hi)
    have hu := (hb _ _ μ Prod.fst Prod.snd E s j (coupling η I) h.size hp
      (fun _ _ he => he.2) hw).2
    have hprice : 1000 * d * log (2 * ((max 1 s.card:ℕ):ℝ)) ≤ listPrice d D / 4 := by
      unfold listPrice
      linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) d)]
    have hm : (μ.condition E).prob (fun t => ¬ hit t) ≤ 1/4 :=
      choices_miss _ _ _ _ (listPrice_bounds h).1 (listPrice_bounds h).2.2 (hu.trans hprice)
    rw [prob_not] at hm
    rw [mul_comm (3/4:ℝ)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hm]) (μ.prob_nn E)).trans
      (le_add_of_nonneg_right (rpow_nonneg (zero_le_one.trans h.hk) _))
  exact (mul_le_of_le_one_left (μ.prob_nn E) (by norm_num)).trans
    ((le_of_not_ge hp).trans (le_add_of_nonneg_left (mul_nonneg (μ.prob_nn E)
      ((μ.condition E).prob_nn _))))

theorem candidate_success (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.ShortBound η K d) :
    1/2 ≤ (draw η I).prob (fun t => (J η K t.1 (t.2 j)).card ≤ D ∧
      t.2 j ∈ candidates η K d D j (J η K t.1 (t.2 j)) t.1) := by
  let μ := draw η I
  let A (t : (I → G) × (I → G)) := J η K t.1 (t.2 j)
  let R := good η K d (@Prod.fst (I → G) (I → G)) Prod.snd
  let Hit (s : Finset I) (t : (I → G) × (I → G)) := t.2 j ∈ candidates η K d D j s t.1
  let S := sets I D
  have hr : μ.prob (fun t => ¬ R t) ≤ exp (-10*L) :=
    (irregular_bound (coupling η I) h.hk hs).trans h.irregular
  have hf : μ.prob (fun t => D < (A t).card) ≤ exp (-L/3) :=
    few_J h hs (short_to_weak hb) j
  have hnum : 12 * exp (-L/3) ≤ 1 := by
    rw [← exp_zero]
    exact absorb_exp (by linarith only [h.L1])
  have hm : 5/6 ≤ μ.prob (fun t => A t ∈ S ∧ R t) := by
    have ht := (μ.prob_mono (P := fun t => ¬ (A t ∈ S ∧ R t))
      (Q := fun t => D < (A t).card ∨ ¬ R t)
      (fun t ht => or_iff_not_imp_right.mpr fun hnot =>
        lt_of_not_ge fun hsize => ht ⟨(mem_sets _).mpr hsize,not_not.mp hnot⟩)).trans
      ((prob_or _ _ _).trans (add_le_add hf hr))
    rw [prob_not] at ht
    have he : exp (-10*L) ≤ exp (-L/3) := exp_le_exp.mpr (by linarith only [h.L1])
    linarith only [ht,he,hnum]
  have hprice : (S.card:ℝ) * K ^ (-(1/100:ℝ)) ≤ exp (-L/3) := by
    refine (mul_le_mul (sets_card h) h.threshold
      (rpow_nonneg (zero_le_one.trans h.hk) _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [h.L1]
  have hu := sum_le_sum (s := S) fun s hs => retained_set j h hb s ((mem_sets _).mp hs)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  have he : (∑ s ∈ S, μ.prob (exactSet η K d j s)) =
      μ.prob (fun t => A t ∈ S ∧ R t) := partition_prob μ A S fun _ => R
  rw [he] at hu
  have hhit : (∑ s ∈ S, μ.prob (fun t => exactSet η K d j s t ∧ Hit s t)) ≤
      μ.prob (fun t => (A t).card ≤ D ∧ Hit (A t) t) := by
    refine (sum_le_sum (s := S) (g := fun s => μ.prob (fun t => A t = s ∧ Hit s t))
      fun s _ => μ.prob_mono fun t ht => ⟨ht.1.1,ht.2⟩).trans ?_
    rw [partition_prob μ A S Hit]
    exact μ.prob_mono fun _ ht => ⟨(mem_sets _).mp ht.1,ht.2⟩
  linarith only [hu,hhit,hm,hprice,hnum]

/-- A list with success at least one half depending only on the strong
coordinates. The sharper size exp(4000 d log(2D)) is in candidates_card. -/
theorem candidate_list (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.ShortBound η K d) (j : I) :
    ∃ book : Finset I → (I → G) → Finset G,
      (∀ s x y, (∀ i ∈ s, x i = y i) → book s x = book s y) ∧
      (∀ s x, ((book s x).card:ℝ) ≤ exp ((D:ℝ)^2/4)) ∧
      1/2 ≤ (draw η I).prob (fun t => (J η K t.1 (t.2 j)).card ≤ D ∧
        t.2 j ∈ book (J η K t.1 (t.2 j)) t.1) :=
  ⟨candidates η K d D j,candidates_depends _ _ _ _ _,
    fun s x => (candidates_card _ _ _ _ _ s x).trans
      (exp_le_exp.mpr (listPrice_bounds h).2.1),candidate_success j h hs hb⟩

end LogRank.MonoidRows
