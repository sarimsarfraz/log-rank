module

public import LogRank.MonoidRows.Parents.Decode
public import LogRank.Stretched.Parents.Numbers
public import LogRank.Stretched.Lists

/-!
# Preparing the two predictors

The first invocation of the entropy theorem predicts a single output
from the sum. The second gives a short list from the padded sum. No
prediction probability on an omitted coordinate is evaluated in a
conditioned law.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows.Parents
open Heat Entropy Entropy.Law Finset Real Stretched
open Stretched.Parents
open scoped Classical

variable {G Ω I : Type} [Fintype G] [AddCommMonoid G] [Fintype Ω]
  [Fintype I] [DecidableEq I] {η : Law G} {μ : Law Ω} {X Y : Ω → I → G}
  {K L t : ℝ} {d D : ℕ}

/-- Removing irregular outcomes costs at most half the original event.
The sum observation uses every position, so deletion hypotheses are vacuous. -/
lemma prepare (hb : MonoidHeat.WeakBound η K d) (hc : MonoidHeat.Coupling η μ X Y)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d) (j : I)
    (hl : Limits d K L (Fintype.card I) t) (P : Ω → Prop)
    (hp : exp (-2*L) ≤ μ.prob P) :
    ∃ E : Ω → Prop, (∀ x, E x → P x) ∧ μ.prob P / 2 ≤ μ.prob E ∧
    truncH (μ.condition E) (fun x => ∑ i, X x i) (fun x => Y x j) (log K/10) ≤ t/4 := by
  let good := fun x => ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)
  let E := fun x => P x ∧ good x
  have h0 : μ.prob P ≤ μ.prob E + μ.prob (fun x => ¬ good x) := by
    refine (μ.prob_mono ?_).trans (prob_or μ E (fun x => ¬ good x))
    exact fun x hx => (em (good x)).imp_left (fun hg => ⟨hx,hg⟩)
  have h1 : μ.prob (fun x => ¬ good x) ≤ exp (-2*L) / 2 :=
    (irregular_bound hc hl.hk hs).trans hl.hirreg
  have h2 : μ.prob P / 2 ≤ μ.prob E := by linarith only [h0,h1,hp]
  have h3 : K ^ (-(1/100:ℝ)) ≤ μ.prob E := by
    linarith only [hl.hthreshold,h2,hp]
  refine ⟨E,fun _ hx => hx.1,h2,?_⟩
  exact (hb Ω I μ X Y E univ j hc hl.hsize h3
    (fun _ _ hx => hx.2) (fun _ _ _ i hi => False.elim (hi (mem_univ i)))).1.trans hl.hcost

lemma predict (h : Parameters d D K L (Fintype.card I))
    (hb : MonoidHeat.WeakBound η K d) (hc : MonoidHeat.Coupling η μ X Y)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d)
    (j : I) (P : Ω → Prop) (hp : exp (-L/2) ≤ μ.prob P) :
    ∃ (g : (I → G) → G) (Q : Ω → Prop), exp (-L) ≤ μ.prob Q ∧
      (∀ x, Q x → P x) ∧ (∀ x, Q x → Y x j = g (X x)) := by
  have h0 : exp (-2*L) ≤ μ.prob P :=
    (exp_le_exp.mpr (by linarith only [h.Lpos])).trans hp
  obtain ⟨E,hE,hEp,hb'⟩ := prepare hb hc hs j h.original P h0
  obtain ⟨g,hg⟩ := exists_guesser (μ.condition E) _ _ (L/4)
    h.original.ht h.original.htL hb'
  let hit := fun x => Y x j = g (∑ i, X x i)
  refine ⟨fun z => g (∑ i, z i), fun x => E x ∧ hit x, ?_, fun x hx => hE x hx.1,
    fun _ hx => hx.2⟩
  rw [← prob_cond_mul μ E hit]
  exact h.guessed.trans (mul_le_mul (by linarith only [hp,hEp]) hg
    (by positivity) (μ.prob_nn E))

lemma list (h : Parameters d D K L (Fintype.card I))
    (hb : MonoidHeat.WeakBound η K d) (hc : MonoidHeat.Coupling η μ X Y)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d)
    (j : I) (P : Ω → Prop) (hp : exp (-L) ≤ μ.prob P)
    {R : Type} [Fintype R] [DecidableEq R] (r₀ : R)
    (hm : 0 < (Fintype.card R:ℝ)) (hm' : (D:ℝ) * log (Fintype.card R:ℝ) ≤ 11*L) :
    ∃ F : G → Finset G, (∀ z, ((F z).card : ℝ) ≤ exp (5*L)) ∧
      3/4 * exp (-2*L) ≤ (experiment η μ I R).prob (fun e => P e.1 ∧
        Y e.1 j ∈ F (total (hidden X (fun _ => r₀) e))) := by
  let t := 5*L
  let s : I → R := fun _ => r₀
  let ν := experiment η μ I R
  let P' : Ω × (R → I → G) → Prop := fun e => P e.1
  have hl : Limits d K L (Fintype.card (R × I)) t := by
    rw [Fintype.card_prod,Nat.cast_mul]
    exact h.expanded hm hm'
  have hp' : exp (-L) ≤ ν.prob P' := by
    rw [show ν.prob P' = μ.prob P from prob_original η μ I R P]
    exact hp
  have h0 : exp (-2*L) ≤ ν.prob P' :=
    (exp_le_exp.mpr (by linarith only [h.Lpos])).trans hp'
  obtain ⟨E,hE,hEp,hb'⟩ := prepare hb (pad_coupling hc s) hs (r₀,j) hl P' h0
  let f := fun e => ∑ i, pad X s e i
  let z := fun e => pad Y s e (r₀,j)
  let F := choices (ν.condition E) f z t
  let hit := fun e => z e ∈ F (f e)
  have hmiss : (ν.condition E).prob (fun e => ¬ hit e) ≤ 1/4 :=
    choices_miss (ν.condition E) f z t hl.ht hl.htL hb'
  rw [prob_not] at hmiss
  refine ⟨F,choices_card (ν.condition E) f z t,?_⟩
  have hq : exp (-2*L) ≤ ν.prob E := h.listed.trans
    ((div_le_div_of_nonneg_right hp' (by norm_num : (0:ℝ) ≤ 2)).trans hEp)
  calc
    _ ≤ (ν.condition E).prob hit * ν.prob E :=
      mul_le_mul (by linarith only [hmiss]) hq (exp_pos _).le ((ν.condition E).prob_nn _)
    _ = ν.prob (fun e => E e ∧ hit e) := by rw [mul_comm,prob_cond_mul]
    _ ≤ _ := by
      refine ν.prob_mono fun e he => ⟨hE e he.1,?_⟩
      have he' : pad Y s e (s j,j) ∈ F (∑ i, pad X s e i) := he.2
      rw [pad_input,pad_sum] at he'
      exact he'

omit [AddCommMonoid G] in
/-- Strong positions are hard to omit, even when the success event is
shrunk after selecting a predictor. -/
lemma hard_of_strong {J : Finset I} {A : Ω → G} (hk : 1 ≤ K) (P : Ω → Prop)
    (hs : ∀ x, P x → ∀ i ∈ J, ¬ weak μ X A K i x) :
    Hard μ X A P J (K ^ (-(1/50:ℝ))) := by
  intro i hi g
  refine (μ.prob_mono ?_).trans (guess_bound μ (view X (univ.erase i)) A g
    (rpow_nonneg (zero_le_one.trans hk) _))
  exact fun x hx => ⟨hx.2,lt_of_not_ge (hs x hx.1 i hi)⟩

end LogRank.MonoidRows.Parents

