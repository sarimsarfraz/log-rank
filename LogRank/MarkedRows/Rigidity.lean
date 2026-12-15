module

public import LogRank.MarkedRows.Symmetry
public import LogRank.MonoidRows.Rigidity.Slot

/-! A deterministic union of strong positions from the input row and
the sum of two output labels. Each successful pair has disjoint parents. -/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Heat Entropy Entropy.Law Finset Real Stretched MonoidRows
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D n : ℕ}

namespace Retune
open MonoidRows.Rigidity

theorem weakList_miss (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (i j : I) :
    (draw η I).prob (fun t =>
      i ∉ J η K t.1 (t.2 j) ∧ t.2 j ∉ weakList η L i t.1) ≤ 2 * exp (-L/2) := by
  refine le_trans ?_ (tail_view h (coupling η I) hs hb le_rfl (by linarith only [h.Lpos])
    (univ.erase i) j)
  refine prob_mono_on _ fun t ht hbad => ⟨?_,?_⟩
  · intro k hk
    have he : k = i := by simpa using hk
    subst k
    exact (erase_weak K i j ht).mpr hbad.1
  rw [F_given_erase η i j ht]
  exact lt_of_not_ge fun hh => hbad.2 (mem_filter.mpr ⟨mem_univ _,hh⟩)

lemma failure_cost (h : MarkedRows.Scale d D n K L) :
    exp (-L/3) + n * (2 * exp (-L/2)) + n * (exp (3 * L) * K ^ (-(1/50:ℝ))) ≤
      3 * exp (-90 * (D:ℝ)) := by
  have h₁ : exp (-L/3) ≤ exp (-90 * (D:ℝ)) :=
    exp_le_exp.mpr (by linarith only [h.hL, h.D1, h.D2, h.D3])
  have h₂ : n * (2 * exp (-L/2)) ≤ exp (-90 * (D:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right h.nL (by positivity : 0 ≤ 2 * exp (-L/2))).trans ?_
    rw [mul_left_comm, ← exp_add]
    exact absorb_exp (by linarith only [h.hL, h.D1, h.D2, h.D3])
  have h₃ : n * (exp (3 * L) * K ^ (-(1/50:ℝ))) ≤ exp (-90 * (D:ℝ)) := by
    calc
      _ ≤ exp (L/80) * (exp (3 * L) * exp (-100 * L)) :=
        mul_le_mul h.nL (mul_le_mul_of_nonneg_left h.weak_scale (exp_pos _).le)
          (mul_nonneg (exp_pos _).le (rpow_nonneg h.Kpos.le _)) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        linarith only [h.hL, h.D1, h.D2, h.D3]
  linarith only [h₁, h₂, h₃]

variable (h : MarkedRows.Scale d D (Fintype.card I) K L)
  (hs : small η K d) (hb : MonoidHeat.WeakBound η K d)

include h hs hb in
lemma prob_unsafe (dec : G → G → G) (j : I) :
    (draw η I).prob
      (fun t => ¬ Safe D dec (J η K t.1) (fun i => weakList η L i t.1) (t.2 j)) ≤
    3 * exp (-90 * (D:ℝ)) := by
  let μ := draw η I
  let P (t : (I → G) × (I → G)) := D < (J η K t.1 (t.2 j)).card
  let Q (i : I) (t : (I → G) × (I → G)) := i ∉ J η K t.1 (t.2 j) ∧ t.2 j ∉ weakList η L i t.1
  let R (i : I) (t : (I → G) × (I → G)) :=
    i ∈ J η K t.1 (t.2 j) ∧ t.2 j ∈ triples dec (weakList η L i t.1)
  have hQ := prob_union_le μ univ Q (fun i _ => weakList_miss h hs hb i j)
  have hR := prob_union_le μ univ R fun i _ =>
    prob_strong_list η K i j (fun x => triples dec (weakList η L i x))
      (fun x y he => congrArg (triples dec) (weakList_depends i x y he)) (fun x => triples_card dec (weakList_card i x)) h.hk
  rw [card_univ] at hQ hR
  refine le_trans ?_ (failure_cost h)
  refine le_trans ?_ (add_le_add ((prob_or μ P (fun t => ∃ i ∈ univ, Q i t)).trans
    (add_le_add (few_J h hs hb j) hQ)) hR)
  refine le_trans ?_ (prob_or _ _ _)
  refine prob_mono_on μ fun t _ ht => ?_
  by_contra! he
  exact ht ⟨le_of_not_gt (fun h => he.1.1 h),
    fun i hi => by_contra fun h => he.1.2 i (mem_univ i) ⟨hi, h⟩,
    fun i hi h => he.2 i (mem_univ i) ⟨hi, h⟩⟩

include h in
lemma prob_decoder {dec : G → G → G}
    (hd : η.E (fun a => η.prob (fun w => dec a (a+w) ≠ w)) ≤ K ^ (-(8:ℝ)))
    {j k : I} (hjk : j ≠ k) :
    (draw η I).prob (fun t => dec (t.2 j) (t.2 j + t.2 k) ≠ t.2 k) ≤
      exp (-90 * (D:ℝ)) := by
  rw [prob_E]
  simp_rw [prob_E] at hd
  let g (a w : G) := @ite ℝ (dec a (a+w) ≠ w) (Classical.propDecidable _) 1 0
  refine (E_right η (fun x => g (x j) (x k))).le.trans ((E_two η hjk g).le.trans (hd.trans ?_))
  rw [rpow_def_of_pos h.Kpos,exp_le_exp]
  linarith only [h.hK,h.D3,h.D2,h.D1]

include h hs hb in
lemma prob_irregular {dec : G → G → G}
    (hd : η.E (fun a => η.prob (fun w => dec a (a+w) ≠ w)) ≤ K ^ (-(8:ℝ)))
    {j k : I} (hjk : j ≠ k)
    (hdis : (draw η I).prob (fun t => ¬ Disjoint (J η K t.1 (t.2 j)) (J η K t.1 (t.2 k))) ≤
      exp (-90 * (D:ℝ))) :
    (draw η I).prob (fun t =>
      ¬ Regular D dec (J η K t.1) (fun i => weakList η L i t.1) (t.2 j, t.2 k)) ≤
    exp (-80 * (D:ℝ)) := by
  let μ := draw η I
  let P (i : I) (t : (I → G) × (I → G)) :=
    ¬ Safe D dec (J η K t.1) (fun l => weakList η L l t.1) (t.2 i)
  have hu := prob_unsafe h hs hb dec
  have hp := (prob_or μ (P j) (P k)).trans (add_le_add (hu j) (hu k))
  have hq := (prob_or μ _ _).trans (add_le_add hp hdis)
  have hr := (prob_or μ _ _).trans (add_le_add (prob_decoder h hd hjk.symm) (prob_decoder h hd hjk))
  have ht := (prob_or μ _ _).trans (add_le_add hq hr)
  refine le_trans ?_ (absorb_exp (c := 9) (a := -90 * (D:ℝ))
    (by linarith only [h.dD, h.d1, h.D2]))
  refine le_trans ?_ (ht.trans_eq (by ring))
  refine prob_mono_on μ fun t _ hbad => ?_
  by_contra! he
  exact hbad ⟨not_not.mp he.1.1.1, not_not.mp he.1.1.2, he.1.2,
    (congrArg (dec (t.2 k)) (add_comm (t.2 j) (t.2 k))).trans he.2.1, he.2.2⟩

end Retune

theorem slot_exists (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (hdec : Decoder η K) :
    ∃ slot : (I → G) → G → Finset I, ∀ j k : I, j ≠ k →
      (draw η I).prob (fun t =>
        ¬ ((J η K t.1 (t.2 j)).card ≤ D ∧ (J η K t.1 (t.2 k)).card ≤ D ∧
          Disjoint (J η K t.1 (t.2 j)) (J η K t.1 (t.2 k)) ∧
          slot t.1 (t.2 j + t.2 k) = J η K t.1 (t.2 j) ∪ J η K t.1 (t.2 k))) ≤
        exp (-80 * (D:ℝ)) := by
  obtain ⟨dec,hd⟩ := hdec 1 (by rw [Nat.cast_one]; exact one_le_pow₀ h.hk)
  rw [MonoidHeat.walk_one] at hd
  refine ⟨fun x => MonoidRows.Rigidity.slot D dec (J η K x) (fun i => MonoidRows.Rigidity.weakList η L i x),?_⟩
  intro j k hjk
  refine le_trans ?_ (Retune.prob_irregular h hs hb hd hjk (rare_collision h hs hb hdec j k hjk))
  refine prob_mono_on _ fun _ _ hbad hg => ?_
  exact hbad ⟨hg.left.size,hg.right.size,hg.disj,hg.slot_eq⟩

end LogRank.MarkedRows
