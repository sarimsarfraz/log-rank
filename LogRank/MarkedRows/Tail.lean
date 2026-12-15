module

public import LogRank.MarkedRows.Strong
public import LogRank.MonoidRows.Tail

/-! Tail estimates at the quadratic scale. The same event argument
as in MonoidRows.Tail applies to both projections. -/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Heat Entropy Entropy.Law Finset Real Stretched MonoidRows
open scoped Classical

variable {Ω B G I : Type} [Fintype Ω] [Fintype G] [Fintype I] [DecidableEq I]
  {d D : ℕ} {K L t : ℝ} {η : Law G} {μ : Law Ω} {X Y : Ω → I → G}
  [AddCommMonoid G]

theorem tail_bound (h : MarkedRows.Scale d D (Fintype.card I) K L)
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

theorem tail_view (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (hc : MonoidHeat.Coupling η μ X Y) (hs : small η K d) (hb : MonoidHeat.WeakBound η K d)
    (ht : L ≤ t) (ht' : t ≤ 10*L) (s : Finset I) (j : I) :
    μ.prob (fun x => (∀ i ∉ s, weak μ X (fun y => Y y j) K i x) ∧
      (posterior μ (view X s) x).push (fun y => Y y j) (Y x j) < exp (-t))
      ≤ 2 * exp (-t/2) := by
  apply tail_bound h hc hs ht ht' (view X s) (fun y => Y y j)
  intro E hE hg hw
  exact (hb Ω I μ X Y E s j hc h.size hE hg hw).2

theorem tail_sum (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (hc : MonoidHeat.Coupling η μ X Y) (hs : small η K d) (hb : MonoidHeat.WeakBound η K d)
    (ht : L ≤ t) (ht' : t ≤ 10*L) (j : I) :
    μ.prob (fun x =>
      (posterior μ (fun y => ∑ i, X y i) x).push (fun y => Y y j) (Y x j) < exp (-t))
      ≤ 2 * exp (-t/2) := by
  have hh := tail_bound h hc hs ht ht' (fun y => ∑ i, X y i) (fun y => Y y j) (fun _ => True)
    (fun E hE hg _ => (hb Ω I μ X Y E univ j hc h.size hE hg
      (fun _ _ _ i hi => False.elim (hi (mem_univ i)))).1)
  simpa only [true_and] using hh

end LogRank.MarkedRows
