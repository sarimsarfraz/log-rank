module

public import LogRank.MonoidRows.Symmetry.Transfer

/-!
# Posterior bounds before and after resampling

It suffices to apply the sum tail to the diagonal coupling. Resampling a
single label preserves the product law, so a Markov bound controls the
fresh mass exceptional set. The erasure tail uses the two-row coupling.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows.Symmetry
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L t : ℝ} {d D : ℕ}

lemma diagonal (η : Law G) (I : Type) [Fintype I] [DecidableEq I] :
    MonoidHeat.Coupling η (η.samples I) id id := by
  have he : (η.samples I).push id = η.samples I :=
    ext_E fun f => E_push _ _ _
  exact ⟨he,he,fun _ _ => rfl⟩

lemma tail_p (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (i : I) (ht : L ≤ t) (ht' : t ≤ 10*L) :
    (η.samples I).prob (fun x => p η (Fintype.card I) (∑ j, x j) (x i) < exp (-t)) ≤
      2 * exp (-t/2) := by
  refine le_trans ?_ (tail_sum h (diagonal η I) hs hb ht ht' i)
  refine prob_mono_on _ fun x hx he => ?_
  simpa only [id_eq,p_given_sum η i hx] using he

lemma fresh_tail (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (i j : I) (B : ℝ) :
    B * (twins η i j).prob (fun w => B ≤ weakMass η i j w.1 ∧
      p η (Fintype.card I) (rest w.1.2 j + w.2.1 i) (w.2.1 i) < exp (-(10*L))) ≤
        2 * exp (-(10*L)/2) := by
  let n := Fintype.card I
  let P (y : I → G) (z : G) := p η n (rest y j + z) z < exp (-(10*L))
  refine (twins_dom η i j B P).trans (le_trans ?_
    (tail_p h hs hb j (by linarith only [h.L1]) le_rfl))
  simp only [prob_E]
  refine le_of_eq (Eq.trans ?_ (MonoidRows.E_update η j _))
  refine (η.samples I).E_congr fun y _ => η.E_congr fun z _ => ?_
  simp only [P,n,MonoidRows.sum_update,Function.update_self]

lemma tail_F (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (i j : I) :
    (draw η I).prob (fun u => i ∉ J η K u.1 (u.2 j) ∧
      F η (Fintype.card I) (rest u.1 i) (u.2 j) < exp (-L)) ≤ 2 * exp (-L/2) := by
  refine le_trans ?_ (tail_view h (coupling η I) hs hb le_rfl
    (by linarith only [h.L1]) (univ.erase i) j)
  refine prob_mono_on _ fun u hu hx => ⟨?_,?_⟩
  · intro k hk
    have hk' : k = i := by simpa using hk
    exact hk'.symm ▸ (erase_weak K i j hu).mpr hx.1
  rw [F_given_erase η i j hu]
  exact hx.2

lemma prob_transpose (η : Law G) (P : (I → G) × (I → G) → Prop) :
    (draw η I).prob (fun u => P (u.2,u.1)) = (draw η I).prob P := by
  rw [prob_E,prob_E]
  exact MonoidRows.E_swap η (fun u => if P u then 1 else 0)

end LogRank.MonoidRows.Symmetry

