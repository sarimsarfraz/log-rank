module
public import LogRank.MarkedRows.Conditional

/-!
# Relative entropy paid by marginal shifts

For any conditional law of an iid tuple the sum of coordinate
divergences is bounded by the divergence of the entire tuple. The
flat-density bound on conditioning controls this by the surprisal of
the observation, sample by sample.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat Finset Real
open scoped Classical

variable {Ω I A B : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
  {ν : Law Ω} {Y : Ω → I → A} {η : Law A}

lemma tensor_predict (q : I → Law A) (h : (ν.push Y).AC (tensor q)) :
    (ν.push Y).E (fun z => log (tensor q z)) =
      ∑ i, (ν.push (fun y => Y y i)).E (fun a => log (q i a)) := by
  simp only [E_push,← E_sum]
  refine ν.E_congr fun x hx => ?_
  exact log_prod fun i _ => (tensor_pos q (h _ (hx.trans_le (ν.le_push Y x))) i).ne'

theorem entropy_subadditive (ν : Law Ω) (Y : Ω → I → A) :
    (ν.push Y).H ≤ ∑ i, (ν.push (fun y => Y y i)).H := by
  let q (i : I) := ν.push (fun y => Y y i)
  have h : (ν.push Y).AC (tensor q) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (push_pos_iff _ _ _).mp hz
    exact (tensor_pos_iff q _).mpr fun i => hx.trans_le (ν.le_push (fun y => Y y i) x)
  have he := KL_nonneg h
  rw [KL,E_sub,tensor_predict q h] at he
  simp only [H,sum_neg_distrib,neg_le_neg_iff]
  exact sub_nonneg.mp he

theorem marginal_KL (q : I → Law A) (h : (ν.push Y).AC (tensor q)) :
    (∑ i, (ν.push (fun y => Y y i)).KL (q i)) ≤ (ν.push Y).KL (tensor q) := by
  simp only [KL,E_sub,sum_sub_distrib,tensor_predict q h]
  have he := entropy_subadditive ν Y
  simp only [H,sum_neg_distrib,neg_le_neg_iff] at he
  exact sub_le_sub_right he _

omit [Fintype B] in
lemma posterior_ac (ν : Law Ω) (F : Ω → B) {x} (hx : 0 < ν x) : (posterior ν F x).AC ν :=
  fun y hy => ((posterior_pos_iff ν F hx y).mp hy).1

lemma posterior_price (ν : Law Ω) (F : Ω → B) {x} (hx : 0 < ν x) :
    (posterior ν F x).KL ν ≤ -log ((ν.push F) (F x)) := by
  rw [push_eq_prob,← log_inv]
  exact KL_le_log (inv_pos.mpr (fiber_pos ν F hx)) (ν.condition_dom _ (fiber_pos ν F hx))

theorem all_labels (h : ν.push Y = η.samples I) (F : Ω → B) {x} (hx : 0 < ν x) :
    (∑ i, ((posterior ν F x).push (fun y => Y y i)).KL η) ≤ -log ((ν.push F) (F x)) := by
  have ha := posterior_ac ν F hx
  have ht : (posterior ν F x).push Y |>.AC (tensor (fun _ => η)) := by
    rw [tensor_const,← h]
    exact ha.push Y
  refine (marginal_KL _ ht).trans ?_
  rw [tensor_const,← h]
  exact (KL_push_le ha Y).trans (posterior_price ν F hx)

theorem prune_KL {p q : Law A} (h : p.AC q) {L : ℝ} (hl : 2 ≤ L) :
    p.prob (fun a => exp L * q a < p a) ≤ p.KL q := by
  have he : p.prob (fun a => exp L * q a < p a) ≤
      ∑ a, (p a * (log (p a) - log (q a)) - p a + q a) := by
    refine sum_le_sum fun a _ => ?_
    split
    next hm =>
      have hp := (mul_nonneg (exp_pos _).le (q.nn a)).trans_lt hm
      have hq := h a hp
      have hh := log_lt_log (mul_pos (exp_pos _) hq) hm
      rw [log_mul (exp_pos _).ne' hq.ne',log_exp] at hh
      linarith only [mul_le_mul_of_nonneg_left
        (show 2 ≤ log (p a) - log (q a) by linarith only [hh,hl]) hp.le,hq]
    exact (sq_nonneg _).trans (hellinger_le (p.nn a) (q.nn a) (h a))
  rwa [sum_add_distrib,sum_sub_distrib,p.total,q.total,sub_add_cancel] at he

end LogRank.MarkedRows
