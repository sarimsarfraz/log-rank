module

public import LogRank.Entropy.Gibbs

/-!
# Finite kernels and relative entropy

All probability spaces here are finite. Each use of log-sum requires
explicit positivity on the support of the original law.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem E_sum (p : Law A) (f : B → A → ℝ) :
    p.E (fun x => ∑ y, f y x) = ∑ y, p.E (f y) := by
  simp only [E,mul_sum]
  exact sum_comm

theorem E_indicator (p : Law A) (x : A) : p.E (fun y => if y = x then 1 else 0) = p x := by
  simp [E]

theorem E_single_pos (p : Law A) {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) {x : A}
    (hx : 0 < p x) (hfx : 0 < f x) : 0 < p.E f :=
  (mul_pos hx hfx).trans_le (single_le_sum (f := fun y => p y * f y)
    (fun y _ => mul_nonneg (p.nn y) (hf y)) (mem_univ x))

theorem exists_of_E_pos (p : Law A) {f : A → ℝ} (hf : 0 < p.E f) :
    ∃ x, 0 < p x ∧ 0 < f x := by
  by_contra! h
  exact hf.not_ge (p.E_le_of_forall_le h)

/-- Sample x from p and then a fresh y from the kernel K x. -/
def bind (p : Law A) (K : A → Law B) : Law B where
  mass y := p.E fun x => K x y
  nn y := p.E_nonneg fun x => (K x).nn y
  total := by rw [← E_sum]; simp only [Law.total,E_const]

theorem bind_apply (p : Law A) (K : A → Law B) (y : B) :
    p.bind K y = p.E (fun x => K x y) := rfl

theorem E_bind (p : Law A) (K : A → Law B) (f : B → ℝ) :
    (p.bind K).E f = p.E (fun x => (K x).E f) := by
  simp only [E,bind_apply,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

@[simp] theorem atom_bind (x : A) (K : A → Law B) : (atom x).bind K = K x := by
  ext y
  rw [bind_apply,atom_E]

@[simp] theorem bind_const (p : Law A) (q : Law B) : p.bind (fun _ => q) = q := by
  ext y
  rw [bind_apply,E_const]

theorem bind_assoc (p : Law A) (K : A → Law B) (L : B → Law C) :
    (p.bind K).bind L = p.bind (fun x => (K x).bind L) := by
  apply ext_E
  intro f
  simp only [E_bind]

theorem bind_pos (p : Law A) (K : A → Law B) {x : A} {y : B}
    (hx : 0 < p x) (hy : 0 < K x y) : 0 < p.bind K y :=
  p.E_single_pos (f := fun z => K z y) (fun z => (K z).nn y) hx hy

theorem bind_pos_iff (p : Law A) (K : A → Law B) (y : B) :
    0 < p.bind K y ↔ ∃ x, 0 < p x ∧ 0 < K x y :=
  ⟨fun h => p.exists_of_E_pos (f := fun z => K z y) h,
    fun ⟨_,hx,hy⟩ => p.bind_pos K hx hy⟩

/-- Keep both the input and output of a channel. -/
def joint (p : Law A) (K : A → Law B) : Law (A × B) where
  mass z := p z.1 * K z.1 z.2
  nn z := mul_nonneg (p.nn _) ((K _).nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Law.total,mul_one]

theorem joint_apply (p : Law A) (K : A → Law B) (z : A × B) :
    p.joint K z = p z.1 * K z.1 z.2 := rfl

theorem E_joint (p : Law A) (K : A → Law B) (f : A × B → ℝ) :
    (p.joint K).E f = p.E (fun x => (K x).E fun y => f (x,y)) := by
  rw [E,Fintype.sum_prod_type]
  simp only [E,joint_apply,mul_sum,mul_assoc]

/-- Absolute continuity of two finite laws. -/
def AC (p q : Law A) : Prop := ∀ x, 0 < p x → 0 < q x

theorem AC.refl (p : Law A) : p.AC p := fun _ h => h

theorem AC.trans {p q r : Law A} (h : p.AC q) (h' : q.AC r) : p.AC r :=
  fun x hx => h' x (h x hx)

theorem AC.bind {p q : Law A} (h : p.AC q) (K : A → Law B) :
    (p.bind K).AC (q.bind K) := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (p.bind_pos_iff K y).mp hy
  exact q.bind_pos K (h x hx) hxy

theorem ac_bind (p : Law A) (K : A → Law B) {x : A} (hx : 0 < p x) :
    (K x).AC (p.bind K) := fun _ hy => p.bind_pos K hx hy

/-- Relative entropy. Theorems about its sign carry an AC hypothesis. -/
def KL (p q : Law A) : ℝ := p.E fun x => log (p x) - log (q x)

theorem KL_nonneg {p q : Law A} (h : p.AC q) : 0 ≤ p.KL q :=
  p.kl_nonneg q q.nn h q.total.le

theorem KL_chain (p : Law A) (K : A → Law B) (r : Law B) :
    p.E (fun x => (K x).KL r) =
    p.E (fun x => (K x).KL (p.bind K)) + (p.bind K).KL r := by
  simp only [KL,E_bind,E_sub]
  ring

private theorem kl_sum {p q : A → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h : ∀ x, 0 < p x → 0 < q x) :
    (∑ x, p x) * (log (∑ x, p x) - log (∑ x, q x)) ≤
      ∑ x, p x * (log (p x) - log (q x)) := by
  let P := ∑ x, p x
  let Q := ∑ x, q x
  rcases (show 0 ≤ P from sum_nonneg fun x _ => hp x).eq_or_lt with he|hP
  · change P * _ ≤ _
    rw [← he,zero_mul]
    exact le_of_eq (sum_eq_zero fun x _ => by
      have hx : p x ≤ P := single_le_sum (f := p) (fun y _ => hp y) (mem_univ x)
      rw [le_antisymm (hx.trans_eq he.symm) (hp x),zero_mul]).symm
  have hQ : 0 < Q := by
    by_contra! hn
    apply hP.not_ge
    exact sum_nonpos fun x _ => le_of_not_gt fun hx =>
      (h x hx).not_ge ((single_le_sum (f := q) (fun y _ => hq y) (mem_univ x)).trans hn)
  have hpt (x : A) :
      p x * (log P - log Q) ≤ p x * (log (p x) - log (q x)) +
        (q x * P / Q - p x) := by
    rcases (hp x).eq_or_lt with hx|hx
    · simp only [← hx,zero_mul,zero_add,sub_zero]
      exact div_nonneg (mul_nonneg (hq x) hP.le) hQ.le
    have hh := log_ratio (p x) (q x * P / Q) hx.le
      (div_nonneg (mul_nonneg (hq x) hP.le) hQ.le)
      (fun _ => div_pos (mul_pos (h _ hx) hP) hQ)
    rw [log_div (mul_pos (h _ hx) hP).ne' hQ.ne',log_mul (h _ hx).ne' hP.ne'] at hh
    linarith
  have hh := sum_le_sum (s := univ) (fun x _ => hpt x)
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,
      show (∑ x, q x) * P / Q = P by exact mul_div_cancel_left₀ _ hQ.ne'] at hh
  simpa only [P,Q,sub_self,add_zero] using hh

private theorem kl_prod_left {p q r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hq : 0 < p → 0 < q) :
    r * p * (log (r * p) - log (r * q)) = r * (p * (log p - log q)) := by
  rcases hp.eq_or_lt with e|hp
  · simp [← e]
  rcases hr.eq_or_lt with e|hr
  · simp [← e]
  rw [log_mul hr.ne' hp.ne',log_mul hr.ne' (hq hp).ne']
  ring

/-- Joint convexity of relative entropy. -/
theorem KL_convex (p : Law A) (K L : A → Law B)
    (h : ∀ x, 0 < p x → (K x).AC (L x)) :
    (p.bind K).KL (p.bind L) ≤ p.E (fun x => (K x).KL (L x)) := by
  simp only [KL,E,bind_apply,mul_sum]
  rw [sum_comm (f := fun x y => p x * (K x y * (log (K x y) - log (L x y))))]
  refine sum_le_sum fun y _ => ?_
  have hac (x : A) (hx : 0 < p x * K x y) : 0 < p x * L x y := by
    have hx' := pos_of_mul_pos_left hx ((K x).nn y); have hy := pos_of_mul_pos_right hx (p.nn x)
    exact mul_pos hx' (h _ hx' _ hy)
  refine (kl_sum (fun x => mul_nonneg (p.nn x) ((K x).nn y))
    (fun x => mul_nonneg (p.nn x) ((L x).nn y)) hac).trans_eq ?_
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nn x).eq_or_lt with hx|hx
  · simp [← hx]
  exact kl_prod_left ((K x).nn y) hx.le (fun hy => h x hx y hy)

/-- Applying the same channel to both laws contracts relative entropy. -/
theorem KL_bind_le {p q : Law A} (h : p.AC q) (K : A → Law B) :
    (p.bind K).KL (q.bind K) ≤ p.KL q := by
  simp only [KL,E,bind_apply]
  calc
    _ ≤ ∑ y, ∑ x, p x * K x y * (log (p x * K x y) - log (q x * K x y)) := by
      refine sum_le_sum fun y _ => kl_sum
        (fun x => mul_nonneg (p.nn x) ((K x).nn y))
        (fun x => mul_nonneg (q.nn x) ((K x).nn y)) ?_
      intro x hx
      have hx' := pos_of_mul_pos_left hx ((K x).nn y); have hy := pos_of_mul_pos_right hx (p.nn x)
      exact mul_pos (h x hx') hy
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      calc
        _ = ∑ y, K x y * (p x * (log (p x) - log (q x))) := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_comm (p x),mul_comm (q x)]
          exact kl_prod_left (p.nn x) ((K x).nn y) (h x)
        _ = _ := by rw [← sum_mul,(K x).total,one_mul]

end LogRank.Entropy.Law
