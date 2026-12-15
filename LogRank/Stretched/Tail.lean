module
public import LogRank.Stretched.Scale
public import LogRank.Stretched.Lists

/-! A small truncated entropy on every sufficiently large event controls
the original lower tail. All strength tests remain in the original law. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω B G I : Type} [Fintype Ω] [Fintype G]

theorem missed (μ : Law Ω) (F : Ω → B) (Z : Ω → G) (P : Ω → Prop)
    {t M : ℝ} (ht : 4 ≤ t) (hM : t/4 ≤ M)
    (hl : ∀ x, P x → (posterior μ F x).push Z (Z x) < exp (-t))
    (hH : exp (-t/2) ≤ μ.prob P → truncH (μ.condition P) F Z M ≤ t/16) :
    μ.prob P ≤ exp (-t/2) := by
  by_contra! hh
  obtain ⟨g,hg⟩ := exists_guesser (μ.condition P) F Z (t/4) (by linarith) hM
    ((hH hh.le).trans_eq (by ring))
  have h := guess_bound μ F Z g (exp_pos (-t)).le
  have he : exp (-t) < exp (-t/2) * (3/4 * exp (-(t/4))) := by
    rw [mul_left_comm, ← exp_add]
    apply (div_lt_iff₀' (by norm_num : (0:ℝ) < 3/4)).mp
    rw [div_eq_inv_mul]
    apply absorb_exp_lt
    linarith
  refine he.not_ge ?_
  calc
    _ ≤ μ.prob P * (μ.condition P).prob (fun x => Z x = g (F x)) :=
      mul_le_mul hh.le hg (by positivity) (μ.prob_nn _)
    _ = _ := prob_cond_mul μ P _
    _ ≤ _ := (μ.prob_mono fun x hx => ⟨hx.2,hl x hx.1⟩).trans h

variable [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {μ : Law Ω} {X Y : Ω → I → G} {K L t : ℝ} {d D : ℕ}

def good (η : Law G) (K : ℝ) (d : ℕ) (X Y : Ω → I → G) (x : Ω) : Prop :=
  ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)

def small (η : Law G) (K : ℝ) (d : ℕ) : Prop :=
  ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d

theorem tail_bound (h : Scale d D (Fintype.card I) K L)
    (hc : Coupling η μ X Y) (hs : small η K d)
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
    (hc : Coupling η μ X Y) (hs : small η K d) (hb : WeakBound η K d)
    (ht : L ≤ t) (ht' : t ≤ 10*L) (s : Finset I) (j : I) :
    μ.prob (fun x => (∀ i ∉ s, weak μ X (fun y => Y y j) K i x) ∧
      (posterior μ (view X s) x).push (fun y => Y y j) (Y x j) < exp (-t))
      ≤ 2 * exp (-t/2) := by
  apply tail_bound h hc hs ht ht' (view X s) (fun y => Y y j)
  intro E hE hg hw
  exact (hb Ω I μ X Y E s j hc h.size hE hg hw).2

theorem tail_sum (h : Scale d D (Fintype.card I) K L)
    (hc : Coupling η μ X Y) (hs : small η K d) (hb : WeakBound η K d)
    (ht : L ≤ t) (ht' : t ≤ 10*L) (j : I) :
    μ.prob (fun x =>
      (posterior μ (fun y => ∑ i, X y i) x).push (fun y => Y y j) (Y x j) < exp (-t))
      ≤ 2 * exp (-t/2) := by
  have hh := tail_bound h hc hs ht ht' (fun y => ∑ i, X y i) (fun y => Y y j) (fun _ => True)
    (fun E hE hg _ => (hb Ω I μ X Y E univ j hc h.size hE hg
      (fun _ _ _ i hi => False.elim (hi (mem_univ i)))).1)
  simpa only [true_and] using hh

end LogRank.Stretched
