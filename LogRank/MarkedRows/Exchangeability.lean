module
public import LogRank.MarkedRows.Marginal
public import LogRank.MarkedRows.Selection

/-!
# Conditioning and label pruning for exchangeable marked records

The labels are iid before conditioning even though the complete records
need only be exchangeable. These hypotheses are used separately.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat MonoidRows Finset Real
open Stretched (prob_push)
open scoped Classical

variable {Ω I A B : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
  {ν : Law Ω} {R : Ω → I → B} {label : B → A} {η : Law A}
  {s : Finset I} {j k : I} {D d : ℕ} {L K : ℝ}

omit [Fintype B] in
lemma coord_law (h : ν.push (fun x i => label (R x i)) = η.samples I) (i : I) :
    ν.push (fun x => label (R x i)) = η := Stretched.coord_law h i

omit [Fintype B] in
lemma label_ac (h : ν.push (fun x i => label (R x i)) = η.samples I)
    {x} (hx : 0 < ν x) (s : Finset I) (i : I) :
    ((posterior ν (view R s) x).push (fun y => label (R y i))).AC η := by
  rw [← coord_law h i]
  exact (posterior_ac ν (view R s) hx).push _

lemma Exchangeable.label_price (h : Exchangeable ν R)
    (hη : ν.push (fun x i => label (R x i)) = η.samples I)
    (hj : j ∉ s) {x} (hx : 0 < ν x) :
    (sᶜ.card:ℝ) * ((posterior ν (view R s) x).push (fun y => label (R y j))).KL η ≤
      -log ((ν.push (view R s)) (view R s x)) := by
  let p := posterior ν (view R s) x
  let d (i : I) := (p.push (fun y => label (R y i))).KL η
  have he (i : I) (hi : i ∈ sᶜ) : d i = d j := by
    have hq := h.same (mem_compl.mp hi) hj hx
    have heq := congrArg (fun q : Law B => q.push label) hq
    simp only [push_comp] at heq
    exact congrArg (fun q => q.KL η) heq
  refine le_trans ?_ ((sum_le_univ_sum_of_nonneg (s := sᶜ)
    (f := d) (fun i => KL_nonneg (label_ac hη hx s i))).trans (all_labels hη (view R s) hx))
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

lemma Exchangeable.prune_cost (h : Exchangeable ν R)
    (hη : ν.push (fun x i => label (R x i)) = η.samples I)
    (hj : j ∉ s) (hl : 2 ≤ L) :
    (sᶜ.card:ℝ) * ν.E (fun x =>
      let q := (posterior ν (view R s) x).push (fun y => R y j)
      q.prob (fun b => exp L * η (label b) < q.push label (label b))) ≤
        (ν.push (view R s)).H := by
  rw [← E_mul_left,H,← E_neg,E_push]
  refine ν.E_mono fun x hx => ?_
  let q := (posterior ν (view R s) x).push (fun y => R y j)
  have ha : (q.push label).AC η := by
    unfold q
    rw [push_comp]
    exact label_ac hη hx s j
  have hp := prune_KL ha hl
  rw [prob_push] at hp
  exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans
    (by unfold q; rw [push_comp]; exact h.label_price hη hj hx)

omit [Fintype I] in
lemma H_view_le {M : ℝ} (hh : ∀ i, (ν.push (fun x => R x i)).H ≤ M) (s : Finset I) :
    (ν.push (view R s)).H ≤ s.card * M := by
  refine (entropy_subadditive ν (view R s)).trans ?_
  simpa only [view,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using
    sum_le_sum (s := univ (α := ↥s)) (fun i _ => hh i)

lemma pruning_price (h : Scale d D (Fintype.card I) K L) (hs : s.card < reveal D) :
    (s.card:ℝ) * exp (D:ℝ) ≤ (sᶜ.card:ℝ) * exp (-45*(D:ℝ)) := by
  have hs' : (s.card:ℝ) ≤ reveal D := Nat.cast_le.mpr hs.le
  have hn : exp (99*(D:ℝ)) ≤ (sᶜ.card:ℝ) := by
    rw [card_compl,Nat.cast_sub (card_le_univ _)]
    linarith only [hs',h.room]
  refine (mul_le_mul_of_nonneg_right (hs'.trans h.reveal_le) (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h.D1]

theorem exchangeability (h : Scale d D (Fintype.card I) K L)
    (he : Exchangeable ν R) (hη : ν.push (fun x i => label (R x i)) = η.samples I)
    (hh : ∀ i, (ν.push (fun x => R x i)).H ≤ exp (D:ℝ)) :
    ∃ s j k, Balanced ν R label η D L s j k := by
  obtain ⟨s,j,k,hs,hj,hk,hjk,hp⟩ := select_pair h.reveal_lt hh (exp_pos _).le h.enough
  refine ⟨s,j,k,hj,hk,hjk,fun _ hx => he.same hj hk hx,?_,?_⟩
  · refine le_trans ?_ hp
    apply ν.E_mono
    intro x hx
    dsimp only [dependence]
    rw [he.same hk hj hx]
  have hpos : (0:ℝ) < sᶜ.card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨j,mem_compl.mpr hj⟩)
  apply le_of_mul_le_mul_left _ hpos
  exact (he.prune_cost hη hj (by linarith only [h.L1])).trans
    ((H_view_le hh s).trans (pruning_price h hs))

end LogRank.MarkedRows
