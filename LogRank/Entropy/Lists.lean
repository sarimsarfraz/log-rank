module

public import LogRank.Entropy.Bound
public import Mathlib.Data.Fintype.BigOperators

/-!
# From the entropy estimate to lists

Split the designated coordinate from the other independent draws.
For each sum, list all labels with posterior probability at least 1/T.
The list has size at most T and every miss costs log T in information.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] [AddCommGroup A] (p : Law A)

theorem iid_split (I : Type) [Fintype I] [DecidableEq I] (i : I) (f : A → A → ℝ) :
    (∑ x : I → A, iid p x * f (x i) (∑ j, x j)) =
    p.E (fun a => ∑ y : {j // j ≠ i} → A, iid p y * f a (a + ∑ j, y j)) := by
  calc
    _ = ∑ z : A × ({j // j ≠ i} → A),
        p z.1 * (iid p z.2 * f z.1 (z.1 + ∑ j, z.2 j)) := by
      refine Fintype.sum_equiv (Equiv.funSplitAt i A) _ _ fun x => ?_
      rw [iid,Fintype.prod_eq_mul_prod_subtype_ne _ i,
        Fintype.sum_eq_add_sum_subtype_ne _ i,mul_assoc]
      rfl
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [E,mul_sum]

private theorem rest_card {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    Fintype.card {j // j ≠ i} = Fintype.card I - 1 := by
  rw [Fintype.card_subtype_compl (fun j => j = i),Fintype.card_subtype_eq]

theorem iid_walk (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = n) (f : A → ℝ) :
    (∑ x : I → A, iid p x * f (∑ j, x j)) = (p.walk n).E f := by
  induction n generalizing I f with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hI
    simp [iid]
  | succ n ih =>
    obtain ⟨i⟩ := (Fintype.card_pos_iff (α := I)).mp (by rw [hI]; omega)
    rw [p.iid_split I i (fun _ z => f z),walk_succ,E_conv]
    refine p.E_congr fun a _ => ?_
    exact ih {j // j ≠ i} (by rw [rest_card,hI]; omega) (fun b => f (a+b))

theorem iid_joint (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = n) (i : I) (f : A → A → ℝ) :
    (∑ x : I → A, iid p x * f (x i) (∑ j, x j)) =
    p.E (fun a => (p.walk (n-1)).E (fun b => f a (a+b))) := by
  rw [iid_split]
  refine p.E_congr fun a _ => ?_
  exact p.iid_walk (n-1) {j // j ≠ i} (by rw [rest_card,hI]) (fun b => f a (a+b))

variable (u : Law A)

/-- Posterior of the first summand given the total. Impossible sums get zero. -/
def post (z x : A) : ℝ := p x * u (z-x) / (p ⊛ u) z

theorem post_nn (z x : A) : 0 ≤ p.post u z x :=
  div_nonneg (mul_nonneg (p.nn _) (u.nn _)) ((p ⊛ u).nn _)

theorem post_total (z : A) : ∑ x, p.post u z x ≤ 1 := by
  simp only [post,← sum_div]
  exact div_le_one_of_le₀ le_rfl ((p ⊛ u).nn z)

theorem post_le_one (z x : A) : p.post u z x ≤ 1 :=
  (single_le_sum (f := p.post u z) (fun _ _ => p.post_nn u z _) (mem_univ x)).trans
    (p.post_total u z)

theorem post_pos {x y : A} (hx : 0 < p x) (hy : 0 < u y) :
    0 < p.post u (x+y) x := by
  rw [post,add_sub_cancel_left]
  exact div_pos (mul_pos hx hy) (p.conv_pos u hx hy)

theorem post_cost :
    p.E (fun x => u.E (fun y => -log (p.post u (x+y) x))) =
    p.H + u.H - (p ⊛ u).H := by
  calc
    _ = p.E (fun x => u.E (fun y => log ((p ⊛ u) (x+y)) - log (p x) - log (u y))) := by
      refine p.E_congr fun x hx => u.E_congr fun y hy => ?_
      rw [post,add_sub_cancel_left,log_div (mul_pos hx hy).ne' (p.conv_pos u hx hy).ne',
        log_mul hx.ne' hy.ne']
      ring
    _ = _ := by
      simp only [H,E_sub,E_const,E_conv]
      ring

theorem list_post (T : ℕ) {ε : ℝ} (hT : 0 < (T:ℝ)) (hl : 0 < log (T:ℝ))
    (he : p.H + u.H - (p ⊛ u).H ≤ log (T:ℝ) * ε) :
    ∃ L : A → Finset A, (∀ z, (L z).card ≤ T) ∧
      p.E (fun x => u.E (fun y => if x ∈ L (x+y) then (0:ℝ) else 1)) ≤ ε := by
  let L := fun z => univ.filter (fun x => 1/(T:ℝ) ≤ p.post u z x)
  refine ⟨L,?_,?_⟩
  · intro z
    have hm : (L z).card * (1/(T:ℝ)) ≤ 1 := by
      calc
        _ = ∑ _ ∈ L z, 1/(T:ℝ) := by simp
        _ ≤ ∑ x ∈ L z, p.post u z x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
        _ ≤ ∑ x, p.post u z x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun x _ _ => p.post_nn u z x)
        _ ≤ _ := p.post_total u z
    rw [mul_one_div,div_le_one hT] at hm
    exact_mod_cast hm
  · have h : p.E (fun x => u.E (fun y =>
        log (T:ℝ) * (if x ∈ L (x+y) then (0:ℝ) else 1))) ≤
        p.E (fun x => u.E (fun y => -log (p.post u (x+y) x))) := by
      refine p.E_mono fun x hx => u.E_mono fun y hy => ?_
      by_cases hs : x ∈ L (x+y)
      · rw [ite_eq_left hs,mul_zero]
        exact neg_nonneg.mpr (log_nonpos (p.post_nn u _ _) (p.post_le_one u _ _))
      have hlt : p.post u (x+y) x < 1/(T:ℝ) :=
        lt_of_not_ge (fun h => hs (mem_filter.mpr ⟨mem_univ _,h⟩))
      have hlog := log_lt_log (p.post_pos u hx hy) hlt
      rw [one_div,log_inv] at hlog
      rw [ite_eq_right hs,mul_one]
      linarith
    rw [post_cost] at h
    simp only [E_mul_left] at h
    exact le_of_mul_le_mul_left (h.trans he) hl

/-- Convert the single-summand information estimate to lists for arbitrary index types. -/
theorem lists_of_loss {n q : ℕ} (hn : 1 ≤ n)
    (h : p.loss n ≤ budget q * log (2 * (n:ℝ))) :
    ListsAt p n (16 * budget q) := by
  intro I _ _ hI i
  let T := (2*n)^(16 * budget q)
  have hn' : 0 < n := hn
  have hT : 0 < (T:ℝ) := by dsimp [T]; positivity
  have hlog : log (T:ℝ) = 16 * (budget q : ℝ) * log (2 * (n:ℝ)) := by
    dsimp [T]
    rw [Nat.cast_pow,log_pow]
    push_cast
    rfl
  have hl : 0 < log (T:ℝ) := by
    rw [hlog]
    have := budget_pos q
    have := log_double_pos hn
    positivity
  have he : p.H + (p.walk (n-1)).H - (p ⊛ p.walk (n-1)).H ≤ log (T:ℝ)*(1/16) := by
    have hle := (p.loss_mono (Nat.sub_le n 1)).trans h
    rw [loss,gain,walk_succ] at hle
    rw [hlog]
    linarith
  obtain ⟨L,hL,hfail⟩ := p.list_post (p.walk (n-1)) T hT hl he
  refine ⟨L,hL,?_⟩
  rw [← p.iid_joint n I hI i (fun a z => if a ∈ L z then 0 else 1)] at hfail
  simpa only [mul_ite,mul_zero,mul_one] using hfail

end LogRank.Entropy.Law
