module
public import LogRank.ScaleBalance.Prediction

/-! Finite-law estimates for simultaneous predictions and majority choices. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer Entropy.Law
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

lemma prob_neg (p : Law X) (A : X → Prop) :
    p.prob (fun x => ¬ A x) + p.prob A = 1 := by
  rw [prob,prob,← sum_add_distrib,← p.total]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : A x <;> simp [h]

omit [Fintype Y] in
lemma union_bound (p : Law X) (S : Finset Y) (A : Y → X → Prop)
    (h : ∀ y ∈ S, p.prob (A y) ≤ b) :
    p.prob (fun x => ∃ y ∈ S, A y x) ≤ S.card * b := by
  induction S using Finset.induction_on with
  | empty => simp [prob]
  | @insert y S hy ih =>
    have he : (fun x => ∃ z ∈ insert y S, A z x) =
        fun x => A y x ∨ ∃ z ∈ S, A z x := by ext; simp
    rw [he,card_insert_of_notMem hy,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (prob_union _ _ _).trans (add_le_add (h _ (mem_insert_self _ _))
      (ih fun z hz => h _ (mem_insert_of_mem hz)))

omit [Fintype Y] in
lemma simultaneous (p : Law X) (S : Finset Y) (A : Y → X → Prop)
    (h : ∀ y ∈ S, p.prob (fun x => ¬ A y x) ≤ b) (hc : S.card * b ≤ 1/2) :
    1/2 ≤ p.prob (fun x => ∀ y ∈ S, A y x) := by
  have hh := prob_neg p (fun x => ∀ y ∈ S, A y x)
  have he : (fun x => ¬ ∀ y ∈ S, A y x) = (fun x => ∃ y ∈ S, ¬ A y x) := by
    ext
    simp only [not_forall,exists_prop]
  rw [he] at hh
  linarith only [hh,(union_bound p S (fun y x => ¬ A y x) h).trans hc]

lemma majority (p : Law X) (A : X → Prop) (f : X → ℝ) (hf : ∀ x, (f x)^2 = 1) :
    ∃ a : ℝ, p.prob A / 2 ≤ p.prob (fun x => A x ∧ 0 < p x ∧ f x = a) := by
  let E := fun a x => A x ∧ 0 < p x ∧ f x = a
  have h : p.prob A ≤ p.prob (E 1) + p.prob (E (-1)) := by
    rw [prob,prob,prob,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rcases (p.nn x).eq_or_lt with hx|hx
    · simp [← hx]
    rcases sq_eq_one_iff.mp (hf x) with he|he <;> norm_num [E,hx,he]
  by_contra! he
  exact absurd h (by linarith only [he 1,he (-1)])

lemma prob_true (p : Law X) : p.prob (fun _ => True) = 1 := by
  simp only [prob,ite_true,p.total]

lemma witness (p : Law X) (A : X → Prop) (h : 0 < p.prob A) : ∃ x, A x := by
  by_contra! hn
  simp [prob,hn] at h

lemma lift_mass (h : Change p₀ p b) {A : X → Prop} (ha : 1/4 ≤ p.prob A) :
    exp (-(b+4)) ≤ p₀.prob A := by
  have he : exp (-4) ≤ 1/4 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 4]
  have hh := he.trans (ha.trans (h.prob A))
  rw [show -(b+4) = -4-b by ring,exp_sub,div_le_iff₀ (exp_pos _),mul_comm]
  exact hh

end LogRank.ScaleBalance
