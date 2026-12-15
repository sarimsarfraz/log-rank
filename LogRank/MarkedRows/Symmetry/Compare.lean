module

public import LogRank.MarkedRows.Tail
public import LogRank.MarkedRows.Tight
public import LogRank.MonoidRows.Symmetry

/-! A forward and a reversed posterior comparison. The estimates
reuse MonoidRows.Symmetry.transfer and the two-row coupling. -/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Heat Entropy Entropy.Law Finset Real Stretched MonoidRows
open scoped Classical

namespace Retune
open MonoidRows.Symmetry

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L t : ℝ} {d D : ℕ}

lemma tail_p (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (i : I) (ht : L ≤ t) (ht' : t ≤ 10*L) :
    (η.samples I).prob (fun x => p η (Fintype.card I) (∑ j, x j) (x i) < exp (-t)) ≤
      2 * exp (-t/2) := by
  refine le_trans ?_ (tail_sum h (diagonal η I) hs hb ht ht' i)
  refine prob_mono_on _ fun x hx he => ?_
  simpa only [id_eq,p_given_sum η i hx] using he

lemma fresh_tail (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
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

lemma tail_F (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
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

section
variable (η : Law G) (i j : I)

lemma comparison_one (h : MarkedRows.Scale d D (Fintype.card I) K L) {t : Pair I G}
    (ht : 0 < draw η I t) :
    (replica η i j t).prob (fun s => comparison η i j K L t (s.1 i)) ≤ exp (-L/2) := by
  let B := exp (-L)
  let C := exp (-L) * exp (-(10*L))
  let P := comparison η i j K L t
  let u := rest t.1 i
  let v := rest t.2 j
  let a := t.2 j
  let x := t.1 i
  let n := Fintype.card I
  have hB : 0 < B := exp_pos _
  have hC : 0 < C := by unfold C; positivity
  by_cases hh : ∃ z, P z
  · obtain ⟨_,he⟩ := hh
    have hprice : 8 * K ^ (-(1/50:ℝ)) ≤ C * (B * exp (-L/2)) := by
      refine (mul_le_mul_of_nonneg_left h.weak_scale (by norm_num : (0:ℝ) ≤ 8)).trans ?_
      unfold C B
      rw [← exp_add,← exp_add,← exp_add]
      exact absorb_exp (by linarith only [h.L1])
    apply le_of_mul_le_mul_left _ hB
    apply le_of_mul_le_mul_left _ hC
    calc
      _ ≤ C * (weakMass η i j t * (replica η i j t).prob (fun s => P (s.1 i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he.1 (Law.prob_nn _ _)) hC.le
      _ ≤ 8 * F η n v x := by
        rw [replica_probability η i j ht P,F,← E_mul_left,← E_mul_left]
        refine η.E_mono fun z _ => ?_
        by_cases hz : P z
        · rw [ite_eq_left hz,mul_one]
          exact hz.2.2
        rw [ite_eq_right hz,mul_zero,mul_zero]
        exact mul_nonneg (by norm_num) (p_nn η _ _ _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left he.2.1.le (by norm_num : (0:ℝ) ≤ 8)).trans hprice
  push Not at hh
  change (replica η i j t).prob (fun s => P (s.1 i)) ≤ _
  simp only [prob,hh,ite_false,sum_const_zero]
  exact (exp_pos _).le

lemma comparison_prob (h : MarkedRows.Scale d D (Fintype.card I) K L) :
    (twins η i j).prob (fun w => comparison η i j K L w.1 (w.2.1 i)) ≤ exp (-L/2) := by
  rw [twin_expect η i j (fun t s => comparison η i j K L t (s.1 i))]
  exact (draw η I).E_le_of_forall_le fun _ ht => comparison_one η i j h ht

theorem tiny {n : ℕ} (h : MarkedRows.Scale d D n K L) :
    K ^ (-(8:ℝ)) ≤ exp (-10*L) := by
  rw [rpow_def_of_pos h.Kpos,exp_le_exp]
  linarith only [h.KL,h.L1]

omit [DecidableEq I] in
lemma remove_price {q : ℝ} (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (he : exp (-L) * q ≤ 2 * exp (-(10*L)/2)) : q ≤ exp (-L/2) := by
  apply le_of_mul_le_mul_left _ (exp_pos (-L))
  rw [← exp_add]
  exact he.trans (absorb_exp (by linarith only [h.L1]))

end

lemma one_side (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (hdec : Decoder η K) (i j : I) :
    (draw η I).prob (fail η K i j) ≤ exp (-L/3) := by
  let μ := twins η i j
  let n := Fintype.card I
  let B := exp (-L)
  let δ := exp (-L/2)
  let X (x : I → G) := p η n (∑ k, x k) (x i) < B
  let T (k : I) (x : I → G) := ¬ Tight η n (x k) (rest x k)
  let A (w : Pair I G × Pair I G) := i ∉ J η K w.1.1 (w.1.2 j) ∧ weakMass η i j w.1 < B
  let C (w : Pair I G × Pair I G) := X w.1.1
  let D₁ (w : Pair I G × Pair I G) := T i w.1.1
  let D₂ (w : Pair I G × Pair I G) := T j w.2.2
  let E (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧ mismatch i j w
  let W (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧
    ¬ Tight η n (w.2.1 i) (rest w.1.2 j)
  let Z (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧
    p η n (rest w.1.2 j + w.2.1 i) (w.2.1 i) < exp (-(10*L))
  let R (w : Pair I G × Pair I G) := comparison η i j K L w.1 (w.2.1 i)
  have hp : 2 * K ^ (-(8:ℝ)) ≤ 2 * exp (-(10*L)/2) :=
    mul_le_mul_of_nonneg_left ((tiny h).trans (exp_le_exp.mpr (by linarith only [h.L1])))
      (by norm_num)
  have hp' : 2 * K ^ (-(8:ℝ)) ≤ δ :=
    hp.trans (absorb_exp (by linarith only [h.L1]))
  have ha : μ.prob A ≤ 2*δ := by
    rw [show μ.prob A = (draw η I).prob (fun u =>
      i ∉ J η K u.1 (u.2 j) ∧ weakMass η i j u < B) from twins_first η i j
      (fun u => i ∉ J η K u.1 (u.2 j) ∧ weakMass η i j u < B)]
    exact tail_F h hs hb i j
  have hc : μ.prob C ≤ 2*δ := by
    rw [show μ.prob C = (draw η I).prob (fun u => X u.1) from twins_first η i j (fun u => X u.1),
      ← prob_push (draw η I) Prod.fst X,(coupling η I).left]
    exact tail_p h hs hb i le_rfl (by linarith only [h.L1])
  have hd₁ : μ.prob D₁ ≤ δ := by
    rw [show μ.prob D₁ = (draw η I).prob (fun u => T i u.1) from twins_first η i j (fun u => T i u.1),
      ← prob_push (draw η I) Prod.fst (T i),(coupling η I).left]
    exact (tight_original η h hdec i).trans hp'
  have hd₂ : μ.prob D₂ ≤ δ := by
    rw [show μ.prob D₂ = (draw η I).prob (fun u => T j u.2) from twins_second η i j (fun u => T j u.2),
      ← prob_push (draw η I) Prod.snd (T j),(coupling η I).right]
    exact (tight_original η h hdec j).trans hp'
  have he : μ.prob E ≤ δ :=
    remove_price h ((cancel_error η i j h hdec (exp_pos _).le).trans hp)
  have hw : μ.prob W ≤ δ :=
    remove_price h ((tight_fresh η h hdec i j B).trans hp)
  have hz : μ.prob Z ≤ δ := remove_price h (fresh_tail h hs hb i j B)
  have hr : μ.prob R ≤ δ := comparison_prob η i j h
  have hi : μ.prob (fun w => A w ∨ C w ∨ D₁ w ∨ D₂ w ∨ E w ∨ W w ∨ Z w ∨ R w)
      ≤ 2*δ + (2*δ + (δ + (δ + (δ + (δ + (δ + δ)))))) := by
    refine (prob_or μ A _).trans (add_le_add ha ?_)
    refine (prob_or μ C _).trans (add_le_add hc ?_)
    refine (prob_or μ D₁ _).trans (add_le_add hd₁ ?_)
    refine (prob_or μ D₂ _).trans (add_le_add hd₂ ?_)
    refine (prob_or μ E _).trans (add_le_add he ?_)
    refine (prob_or μ W _).trans (add_le_add hw ?_)
    exact (prob_or μ Z R).trans (add_le_add hz hr)
  rw [← twins_first η i j]
  refine (prob_mono_on μ ?_).trans (hi.trans ?_)
  · rintro ⟨t,s⟩ ht hfail
    by_cases hA : weakMass η i j t < B
    · exact Or.inl ⟨hfail.1,hA⟩
    refine Or.inr (or_iff_not_imp_left.mpr fun hC =>
      or_iff_not_imp_left.mpr fun hD₁ => or_iff_not_imp_left.mpr fun hD₂ =>
      or_iff_not_imp_left.mpr fun hE => or_iff_not_imp_left.mpr fun hW =>
      or_iff_not_imp_left.mpr fun hZ => ?_)
    have hB := le_of_not_gt hA
    refine ⟨hB,(mem_filter.mp hfail.2).2,?_⟩
    exact transfer η ht (le_of_not_gt hC) (le_of_not_gt fun h => hZ ⟨hB,h⟩)
      (not_not.mp hD₁) (not_not.mp fun h => hW ⟨hB,h⟩) (not_not.mp hD₂)
      (fun h => hE ⟨hB,h⟩)
  have hcost : 10 * exp (-L/2) ≤ exp (-L/3) := absorb_exp (by linarith only [h.L1])
  linarith only [hcost]

end Retune

end LogRank.MarkedRows
