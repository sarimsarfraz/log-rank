module
public import LogRank.Heat.WeakScale

/-! The two shifts needed to erase a weak coordinate are a partial sum
and that sum minus the realized output label. -/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I Ω : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
    [Fintype Ω] {η : Law G} {μ : Law Ω} {X : Ω → I → G} {A : Ω → G}
    {E : Ω → Prop} {K d : ℝ} {n : ℕ}

/-- The noise reference dominates either orientation of a letter. -/
structure Oriented (η θ : Law G) : Prop where
  dom : ∀ a, η a ≤ 2 * θ a
  neg : ∀ a, η a ≤ 2 * θ (-a)

namespace Kernel
variable {θ : Law G} (W : Kernel θ) (T : Grid)

omit [AddCommGroup G] in
private lemma log_regular (h : WeakScale K d n) {a : G} (ha : K ^ (-2*d) ≤ 2 * θ a) :
    0 < θ a ∧ log (2 / θ a) ≤ 3*d*log K := by
  have hp := h.K_pos
  have he := log_le_log (rpow_pos_of_pos hp _) ha
  have ht : 0 < θ a := by linarith [(rpow_pos_of_pos hp _).trans_le ha]
  refine ⟨ht,?_⟩
  rw [log_rpow hp,log_mul two_ne_zero ht.ne'] at he
  rw [log_div two_ne_zero ht.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left h.large h.d_pos.le,h.degree]

theorem D_regular (h : WeakScale K d n) (ho : Oriented η θ) {a : G} (ha : regular η K d a) :
    W.D 1 a ≤ 3*d*log K := by
  rw [D,p_one]
  obtain ⟨hp,hl⟩ := log_regular h (le_trans ha (ho.dom a))
  exact W.step.E_le_of_forall_le fun q _ => (W.log_shift hp q).trans hl

omit [DecidableEq I] in
private lemma shift_sum (h : WeakScale K d (Fintype.card I)) (ho : Oriented η θ)
    (x : I → G) (hx : ∀ i, regular η K d (x i)) (J : Finset I) {m : ℕ}
    (hm : J.card ≤ m) (q : G) :
    log (W.step q) - log (W.step (q + ∑ j ∈ J, x j)) ≤ 3 * m * d * log K := by
  have hreg (i : I) := log_regular h (le_trans (hx i) (ho.dom (x i)))
  refine (W.log_word J x (fun i _ => (hreg i).1) q).trans ?_
  calc
    _ ≤ ∑ _ ∈ J, 3*d*log K := sum_le_sum fun i _ => (hreg i).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have := h.d_pos
      have := h.log_pos
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
        (by positivity : 0 ≤ 3*d*log K)).trans_eq (by ring)

omit [DecidableEq I] in
theorem D_regular_sum (h : WeakScale K d (Fintype.card I)) (ho : Oriented η θ)
    (x : I → G) (hx : ∀ i, regular η K d (x i)) (J : Finset I) {m : ℕ}
    (hm : J.card ≤ m) :
    W.D 1 (∑ j ∈ J, x j) ≤ 3 * m * d * log K := by
  rw [D,p_one]
  exact W.step.E_le_of_forall_le fun q _ => W.shift_sum h ho x hx J hm q

omit [DecidableEq I] in
theorem D_regular_sub (h : WeakScale K d (Fintype.card I)) (ho : Oriented η θ)
    (x : I → G) (hx : ∀ i, regular η K d (x i)) (J : Finset I)
    {a : G} (ha : regular η K d a) :
    W.D 1 ((∑ j ∈ J, x j) - a) ≤ 6 * Fintype.card I * d * log K := by
  rw [D,p_one]
  refine W.step.E_le_of_forall_le fun q _ => ?_
  obtain ⟨hp,hl⟩ := log_regular h (le_trans ha (ho.neg a))
  have hh := (W.log_shift hp (q + ∑ j ∈ J, x j)).trans hl
  rw [sub_eq_add_neg _ a,← add_assoc]
  linarith [W.shift_sum h ho x hx J J.card_le_univ q,
    mul_le_mul_of_nonneg_left h.count_real
      (mul_nonneg h.d_pos.le h.log_pos.le)]

private lemma cost_nn (h : WeakScale K d n) : 0 ≤ 6 * n * d * log K := by
  have := h.d_pos
  have := h.log_pos
  positivity

theorem partial_sum (h : WeakScale K d (Fintype.card I)) (ho : Oriented η θ) {m : ℕ} (hm : 1 ≤ m)
    (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E) (hX : μ.push X = η.samples I)
    (hx : ∀ x, 0 < μ x → E x → ∀ j, regular η K d (X x j)) (S : Finset I)
    {i : I} (hi : i ∉ S) :
    (μ.condition E).E (fun x =>
      W.avgDefect T m (∑ j ∈ S, X x j) (X x i)) ≤
        price T K d (Fintype.card I) := by
  rw [rpow_neg h.K_pos.le] at he
  have hp := h.K_pos
  refine W.list_estimate μ X T hm hX ho.dom i (by positivity) he (cost_nn h)
    (fun x => ∑ j ∈ S, X x j) (fun x => {∑ j ∈ S, x j}) ?_ ?_ ?_
  · intro x a
    congr 1
    exact sum_congr rfl fun j hj => Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _
  · intro x
    simpa only [card_singleton,Nat.cast_one] using one_le_rpow h.one (by norm_num : (0:ℝ) ≤ 1/50)
  intro x hμ hx'
  refine ⟨mem_singleton_self _,(W.D_regular_sum h ho _ (hx _ hμ hx') S S.card_le_univ).trans ?_⟩
  linarith [cost_nn h]

theorem partial_sub (h : WeakScale K d (Fintype.card I)) (ho : Oriented η θ) {m : ℕ} (hm : 1 ≤ m)
    (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E) (hX : μ.push X = η.samples I)
    (hx : ∀ x, 0 < μ x → E x → ∀ j, regular η K d (X x j))
    (ha : ∀ x, 0 < μ x → E x → regular η K d (A x)) (S : Finset I)
    {i : I} (hi : i ∉ S) (hw : ∀ x, 0 < μ x → E x → weak μ X A K i x) :
    (μ.condition E).E (fun x =>
      W.avgDefect T m ((∑ j ∈ S, X x j) - A x) (X x i)) ≤
        price T K d (Fintype.card I) := by
  rw [rpow_neg h.K_pos.le] at he
  have hp := h.K_pos
  refine W.list_estimate μ X T hm hX ho.dom i (by positivity) he (cost_nn h)
    (fun x => (∑ j ∈ S, X x j) - A x)
    (fun x => (candidates μ X A K i x).image (fun a => (∑ j ∈ S, x j) - a)) ?_ ?_ ?_
  · intro x a
    rw [candidates_update]
    have he : ∑ j ∈ S, Function.update x i a j = ∑ j ∈ S, x j :=
      sum_congr rfl fun j hj => Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _
    rw [he]
  · intro x
    exact (Nat.cast_le.mpr card_image_le).trans (candidates_card μ X A h.K_pos i x)
  intro x hμ hx'
  exact ⟨mem_image_of_mem _ ((weak_iff μ X A).mp (hw x hμ hx')),
    W.D_regular_sub h ho _ (hx x hμ hx') S (ha x hμ hx')⟩

end Kernel
end LogRank.Heat

