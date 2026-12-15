module
public import LogRank.Stretched.Square.Rigidity
public import LogRank.Stretched.Exchange

/-!
# The cost of discarding exceptional pairs

Three weak-list entries give at most exp(3L) possibilities. A strong
position is guessed by this list with very small probability, because
the list depends only on the other coordinates.
-/

@[expose] public section
noncomputable section
namespace LogRank.Stretched.Square
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D n : ℕ}

lemma failure_cost (h : Scale d D n K L) :
    exp (-L/3) + n * (2 * exp (-L/2)) + n * (exp (3 * L) * K ^ (-(1/50:ℝ))) ≤
      3 * exp (-50 * (D:ℝ)^2) := by
  have h₁ : exp (-L/3) ≤ exp (-50 * (D:ℝ)^2) :=
    exp_le_exp.mpr (by linarith only [h.hL, h.D1, h.D2, h.D3])
  have h₂ : n * (2 * exp (-L/2)) ≤ exp (-50 * (D:ℝ)^2) := by
    refine (mul_le_mul_of_nonneg_right h.nL (by positivity : 0 ≤ 2 * exp (-L/2))).trans ?_
    rw [mul_left_comm, ← exp_add]
    exact absorb_exp (by linarith only [h.hL, h.D1, h.D2, h.D3])
  have h₃ : n * (exp (3 * L) * K ^ (-(1/50:ℝ))) ≤ exp (-50 * (D:ℝ)^2) := by
    calc
      _ ≤ exp (L/80) * (exp (3 * L) * exp (-100 * L)) :=
        mul_le_mul h.nL (mul_le_mul_of_nonneg_left h.weak_scale (exp_pos _).le)
          (mul_nonneg (exp_pos _).le (rpow_nonneg h.Kpos.le _)) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        linarith only [h.hL, h.D1, h.D2, h.D3]
  linarith only [h₁, h₂, h₃]

variable (h : Scale d D (Fintype.card I) K L)
  (hparent : ∀ j : I,
    (Rows.draw η I).prob (fun t => D < (Rows.J η K t.1 (t.2 j)).card) ≤ exp (-L/3))
  (W : I → (I → G) → Finset G)
  (hw : ∀ i x y, (∀ k, k ≠ i → x k = y k) → W i x = W i y)
  (hwc : ∀ i x, ((W i x).card : ℝ) ≤ exp L)
  (hwm : ∀ i j, (Rows.draw η I).prob
    (fun t => i ∉ Rows.J η K t.1 (t.2 j) ∧ t.2 j ∉ W i t.1) ≤ 2 * exp (-L/2))

include h hparent hw hwc hwm

lemma prob_unsafe (j : I) :
    (Rows.draw η I).prob
      (fun t => ¬ Safe D (Rows.J η K t.1) (fun i => W i t.1) (t.2 j)) ≤
    3 * exp (-50 * (D:ℝ)^2) := by
  let μ := Rows.draw η I
  let P (t : (I → G) × (I → G)) := D < (Rows.J η K t.1 (t.2 j)).card
  let Q (i : I) (t : (I → G) × (I → G)) := i ∉ Rows.J η K t.1 (t.2 j) ∧ t.2 j ∉ W i t.1
  let R (i : I) (t : (I → G) × (I → G)) :=
    i ∈ Rows.J η K t.1 (t.2 j) ∧ t.2 j ∈ triples (W i t.1)
  have hQ := prob_union_le μ univ Q (fun i _ => hwm i j)
  have hR := prob_union_le μ univ R fun i _ =>
    prob_strong_list η K i j (fun x => triples (W i x))
      (fun x y he => congrArg triples (hw i x y he)) (fun x => triples_card (hwc i x)) h.hk
  rw [card_univ] at hQ hR
  refine le_trans ?_ (failure_cost h)
  refine le_trans ?_ (add_le_add ((prob_or μ P (fun t => ∃ i ∈ univ, Q i t)).trans
    (add_le_add (hparent j) hQ)) hR)
  refine le_trans ?_ (prob_or _ _ _)
  refine prob_mono_on μ fun t _ ht => ?_
  by_contra! he
  exact ht ⟨le_of_not_gt (fun h => he.1.1 h),
    fun i hi => by_contra fun h => he.1.2 i (mem_univ i) ⟨hi, h⟩,
    fun i hi h => he.2 i (mem_univ i) ⟨hi, h⟩⟩

lemma prob_irregular (hdis : ∀ j k : I, j ≠ k → (Rows.draw η I).prob
      (fun t => ¬ Disjoint (Rows.J η K t.1 (t.2 j)) (Rows.J η K t.1 (t.2 k))) ≤
      exp (-50 * (D:ℝ)^2)) {j k : I} (hjk : j ≠ k) :
    2 * (Rows.draw η I).prob (fun t =>
      ¬ Regular D (Rows.J η K t.1) (fun i => W i t.1) (t.2 j, t.2 k)) ≤
    exp (-40 * (D:ℝ)^2) := by
  let μ := Rows.draw η I
  let P (i : I) (t : (I → G) × (I → G)) :=
    ¬ Safe D (Rows.J η K t.1) (fun l => W l t.1) (t.2 i)
  have hu := prob_unsafe h hparent W hw hwc hwm
  have hp := (prob_or μ (P j) (P k)).trans (add_le_add (hu j) (hu k))
  have hq := (prob_or μ _ _).trans (add_le_add hp (hdis j k hjk))
  refine le_trans ?_ (absorb_exp (c := 14) (a := -50 * (D:ℝ)^2)
    (by linarith only [h.dD, h.d1, h.D2]))
  have hu' : μ.prob (fun t =>
      ¬ Regular D (Rows.J η K t.1) (fun i => W i t.1) (t.2 j, t.2 k)) ≤
      exp (-50 * (D:ℝ)^2) * 7 := by
    refine le_trans ?_ (hq.trans_eq (by ring))
    refine prob_mono_on μ fun t _ ht => ?_
    by_contra! he
    exact ht ⟨not_not.mp he.1.1, not_not.mp he.1.2, he.2⟩
  linarith only [hu']

end LogRank.Stretched.Square
