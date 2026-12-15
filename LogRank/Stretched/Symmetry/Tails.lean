module

public import LogRank.Stretched.Symmetry.Transfer
public import LogRank.Stretched.Exchange

/-!
# Posterior bounds before and after resampling

It suffices to apply the sum tail to the diagonal coupling. Resampling a
single label preserves the product law, so a Markov bound controls the
fresh mass exceptional set. The erasure tail uses the two-row coupling.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched.Symmetry
open Heat Heat.Rows Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L t : ℝ} {d D : ℕ}

lemma diagonal (η : Law G) (I : Type) [Fintype I] [DecidableEq I] :
    Coupling η (η.samples I) id id := by
  have he : (η.samples I).push id = η.samples I :=
    ext_E fun f => E_push _ _ _
  exact ⟨he,he,fun _ _ => rfl⟩

lemma tail_p (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : WeakBound η K d) (i : I) (ht : L ≤ t) (ht' : t ≤ 10*L) :
    (η.samples I).prob (fun x => p η (Fintype.card I) (∑ j, x j) (x i) < exp (-t)) ≤
      2 * exp (-t/2) := by
  refine le_trans ?_ (tail_sum h (diagonal η I) hs hb ht ht' i)
  refine prob_mono_on _ fun x hx he => ?_
  simpa only [id_eq,p_given_sum η i hx] using he

lemma E_refresh (η : Law G) (L : ℝ) (i : I) :
    (η.samples I).E (fun x => refresh η (Fintype.card I) L (∑ j, x j) (x i)) =
    (η.samples I).prob (fun x => p η (Fintype.card I) (∑ j, x j) (x i) < exp (-(10*L))) := by
  rw [prob_E]
  refine Eq.trans ?_ (Rows.E_update η i _)
  refine (η.samples I).E_congr fun x _ => ?_
  rw [refresh,prob_E]
  refine η.E_congr fun z _ => ?_
  simp only [Rows.sum_update,Function.update_self]

lemma tail_refresh (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : WeakBound η K d) (i : I) :
    (η.samples I).prob (fun x =>
      exp (-2*L) < refresh η (Fintype.card I) L (∑ j, x j) (x i)) ≤ 2 * exp (-3*L) := by
  apply le_of_mul_le_mul_left _ (exp_pos (-2*L))
  refine le_trans (prob_markov (η.samples I)
    (f := fun x => refresh η (Fintype.card I) L (∑ j, x j) (x i))
    (fun _ => η.prob_nn _) _ (fun _ _ hh => hh.le)) ?_
  rw [E_refresh,mul_left_comm,← exp_add]
  exact (tail_p h hs hb i (by linarith only [h.L1]) le_rfl).trans_eq (by ring_nf)

lemma tail_F (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : WeakBound η K d) (i j : I) :
    (draw η I).prob (fun u => i ∉ J η K u.1 (u.2 j) ∧
      F η (Fintype.card I) ((∑ k, u.1 k) - u.1 i) (u.2 j) < exp (-L)) ≤ 2 * exp (-L/2) := by
  refine le_trans ?_ (tail_view h (coupling η I) hs hb le_rfl
    (by linarith only [h.L1]) (univ.erase i) j)
  refine prob_mono_on _ fun u hu hx => ⟨?_,?_⟩
  · intro k hk
    have hk' : k = i := by simpa using hk
    exact hk'.symm ▸ (erase_weak (erase_law η I) K i j hu).mpr hx.1
  rw [F_given_erase η i j hu]
  exact hx.2

lemma prob_transpose (η : Law G) (P : (I → G) × (I → G) → Prop) :
    (draw η I).prob (fun u => P (u.2,u.1)) = (draw η I).prob P := by
  rw [prob_E,prob_E]
  exact Rows.E_swap η (fun u => if P u then 1 else 0)

end LogRank.Stretched.Symmetry
