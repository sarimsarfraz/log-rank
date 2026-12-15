module
public import LogRank.MonoidRows.Robust
public import LogRank.Stretched.Tail

/-! Posterior tail estimates with an additive monoid total. -/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {Ω B G I : Type} [Fintype Ω] [Fintype G] [Fintype I] [DecidableEq I]
  {d D : ℕ} {K L t : ℝ} {η : Law G} {μ : Law Ω} {X Y : Ω → I → G}

theorem irregular_bound [AddCommMonoid G] (hc : MonoidHeat.Coupling η μ X Y) (hk : 1 ≤ K)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d) :
    μ.prob (fun x => ¬ ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) ≤
       2 * (Fintype.card I:ℝ) * K ^ (-(d:ℝ)) := by
  have h (W : Ω → I → G) (hW : μ.push W = η.samples I) (i : I) :
      μ.prob (fun x => ¬ regular η K d (W x i)) ≤ K ^ (-(d:ℝ)) := by
    rw [← prob_push μ (fun x => W x i) (fun z => ¬ regular η K d z), coord_law hW]
    exact irregular_single hk hs
  let bad (i : I) (x : Ω) := ¬ regular η K d (X x i) ∨ ¬ regular η K d (Y x i)
  have he (x) : (¬ ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) ↔
      ∃ i ∈ univ, bad i x := by simp only [bad, not_forall, not_and_or, mem_univ, true_and]
  simp_rw [he]
  refine (prob_union_le μ univ bad (b := K ^ (-(d:ℝ)) + K ^ (-(d:ℝ))) ?_).trans ?_
  · intro i _
    exact (prob_or μ _ _).trans (add_le_add (h X hc.left i) (h Y hc.right i))
  rw [card_univ]
  exact le_of_eq (by ring)

variable [AddCommMonoid G]

theorem short_to_weak (hb : MonoidHeat.ShortBound η K d) : MonoidHeat.WeakBound η K d := by
  intro Ω I _ _ _ μ X Y E J j hc hn he hr hw
  have h : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
  have h' : ((max 1 J.card:ℕ):ℝ) ≤ Fintype.card I :=
    Nat.cast_le.mpr (max_le h (card_le_univ _))
  have hh := log_le_log (by positivity : 0 < 2 * ((max 1 J.card:ℕ):ℝ))
    (mul_le_mul_of_nonneg_left h' (by norm_num))
  have hhh := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1000 * d)
  obtain ⟨h₁,h₂⟩ := hb Ω I μ X Y E J j hc hn he hr hw
  exact ⟨h₁.trans hhh,h₂.trans hhh⟩

theorem tail_bound (h : Scale d D (Fintype.card I) K L)
    (hc : MonoidHeat.Coupling η μ X Y) (hs : small η K d)
    (ht : L ≤ t) (ht' : t ≤ 10*L)
    (F : Ω → B) (Z : Ω → G) (P : Ω → Prop)
    (he : ∀ E : Ω → Prop, K ^ (-(1/100:ℝ)) ≤ μ.prob E →
      (∀ x, 0 < μ x → E x → good η K d X Y x) →
      (∀ x, 0 < μ x → E x → P x) →
      truncH (μ.condition E) F Z (log K / 10) ≤ 1000 * d * log (2*(Fintype.card I:ℝ))) :
    μ.prob (fun x => P x ∧ (posterior μ F x).push Z (Z x) < exp (-t)) ≤
      2 * exp (-t/2) := by
  let E (x) := P x ∧ (posterior μ F x).push Z (Z x) < exp (-t)
  let R := good η K d X Y
  have h0 := h.L1
  have h1 : exp (-10*L) ≤ exp (-t/2) := exp_le_exp.mpr (by linarith)
  have hr : μ.prob (fun x => ¬ R x) ≤ exp (-t/2) :=
    (irregular_bound hc h.hk hs).trans (h.irregular.trans h1)
  have hh : μ.prob (fun x => E x ∧ R x) ≤ exp (-t/2) := by
    refine missed μ F Z _ (by linarith) (M := log K / 10)
      (by linarith only [h.truncation,ht',h0]) (fun x hx => hx.1.2) ?_
    intro hm
    exact (he _ (h.threshold.trans (h1.trans hm)) (fun _ _ hx => hx.2)
      (fun _ _ hx => hx.1.1)).trans (h.budget.trans (by linarith))
  rw [two_mul]
  refine le_trans ?_ ((prob_or μ _ _).trans (add_le_add hh hr))
  exact μ.prob_mono fun x hx => if hrx : R x then Or.inl ⟨hx,hrx⟩ else Or.inr hrx

theorem tail_view (h : Scale d D (Fintype.card I) K L)
    (hc : MonoidHeat.Coupling η μ X Y) (hs : small η K d) (hb : MonoidHeat.WeakBound η K d)
    (ht : L ≤ t) (ht' : t ≤ 10*L) (s : Finset I) (j : I) :
    μ.prob (fun x => (∀ i ∉ s, weak μ X (fun y => Y y j) K i x) ∧
      (posterior μ (view X s) x).push (fun y => Y y j) (Y x j) < exp (-t))
      ≤ 2 * exp (-t/2) := by
  apply tail_bound h hc hs ht ht' (view X s) (fun y => Y y j)
  intro E hE hg hw
  exact (hb Ω I μ X Y E s j hc h.size hE hg hw).2

theorem tail_sum (h : Scale d D (Fintype.card I) K L)
    (hc : MonoidHeat.Coupling η μ X Y) (hs : small η K d) (hb : MonoidHeat.WeakBound η K d)
    (ht : L ≤ t) (ht' : t ≤ 10*L) (j : I) :
    μ.prob (fun x =>
      (posterior μ (fun y => ∑ i, X y i) x).push (fun y => Y y j) (Y x j) < exp (-t))
      ≤ 2 * exp (-t/2) := by
  have hh := tail_bound h hc hs ht ht' (fun y => ∑ i, X y i) (fun y => Y y j) (fun _ => True)
    (fun E hE hg _ => (hb Ω I μ X Y E univ j hc h.size hE hg
      (fun _ _ _ i hi => False.elim (hi (mem_univ i)))).1)
  simpa only [true_and] using hh

end LogRank.MonoidRows

