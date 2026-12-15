module

public import LogRank.GroupEntropy.Products

/-!
# Conditional entropy of a finite input given an arbitrary observation

The observation can take values in an infinite type. We only sum over
the finite image of the experiment.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A B Θ : Type} [Fintype A] [Fintype B] (p : Law A) (q : Law B) (Z : A → B → Θ)

def cell (z : Θ) (x : A) : ℝ := p x * q.E fun y => if Z x y = z then 1 else 0
def observed (z : Θ) : ℝ := ∑ x, cell p q Z z x
def posterior (z : Θ) (x : A) : ℝ := cell p q Z z x / observed p q Z z

/-- Conditional Shannon entropy of X given Z(X,Y) for independent X,Y. -/
def condH : ℝ := p.E fun x => q.E fun y => -log (posterior p q Z (Z x y) x)

theorem cell_nn (z : Θ) (x : A) : 0 ≤ cell p q Z z x :=
  mul_nonneg (p.nn x) (q.E_nonneg fun _ => by split <;> simp)

theorem cell_pos {x : A} {y : B} (hx : 0 < p x) (hy : 0 < q y) :
    0 < cell p q Z (Z x y) x := by
  refine mul_pos hx (q.E_single_pos (f := fun b => if Z x b = Z x y then 1 else 0)
    (fun _ => by split <;> simp) hy ?_)
  simp

theorem observed_nn (z : Θ) : 0 ≤ observed p q Z z :=
  sum_nonneg fun x _ => cell_nn p q Z z x

theorem cell_le (z : Θ) (x : A) : cell p q Z z x ≤ observed p q Z z :=
  single_le_sum (f := cell p q Z z) (fun _ _ => cell_nn p q Z _ _) (mem_univ x)

theorem posterior_nn (z : Θ) (x : A) : 0 ≤ posterior p q Z z x :=
  div_nonneg (cell_nn _ _ _ _ _) (observed_nn _ _ _ _)

theorem posterior_le (z : Θ) (x : A) : posterior p q Z z x ≤ 1 :=
  div_le_one_of_le₀ (cell_le p q Z z x) (observed_nn _ _ _ _)

theorem posterior_pos {x : A} {y : B} (hx : 0 < p x) (hy : 0 < q y) :
    0 < posterior p q Z (Z x y) x := by
  have h := cell_pos p q Z hx hy
  exact div_pos h (h.trans_le (cell_le p q Z _ _))

theorem posterior_total (z : Θ) : ∑ x, posterior p q Z z x ≤ 1 := by
  simp only [posterior,← sum_div]
  exact div_le_one_of_le₀ le_rfl (observed_nn p q Z z)

def outcomes : Finset Θ := univ.image (fun a : A × B => Z a.1 a.2)

theorem cells_sum (f : Θ → A → ℝ) :
    (∑ z ∈ outcomes Z, ∑ x, cell p q Z z x * f z x) =
    p.E (fun x => q.E fun y => f (Z x y) x) := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [cell,E,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h : Z x y ∈ outcomes Z := mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
  rw [sum_eq_single_of_mem (Z x y) h (fun z _ hz => by simp [Ne.symm hz])]
  simp [mul_assoc]

theorem observed_total : ∑ z ∈ outcomes Z, observed p q Z z = 1 := by
  simpa only [observed,mul_one,E_const] using cells_sum p q Z (fun _ _ => 1)

/-- A code of total weight at most D bounds conditional entropy up
to the additive constant D−1. -/
theorem code_bound (b : Θ → A → ℝ) (D : ℝ) (hb : ∀ z x, 0 ≤ b z x)
    (hp : ∀ x y, 0 < p x → 0 < q y → 0 < b (Z x y) x)
    (hs : ∀ z, ∑ x, b z x ≤ D) :
    condH p q Z ≤ p.E (fun x => q.E (fun y => -log (b (Z x y) x))) + (D - 1) := by
  have hpos (z : Θ) (x : A) (h : 0 < cell p q Z z x) : 0 < b z x := by
    unfold cell at h
    have he := pos_of_mul_pos_right h (p.nn x)
    obtain ⟨y,hy,hy'⟩ := q.exists_of_E_pos he
    have hz : Z x y = z := by split at hy' <;> simp_all only [lt_self_iff_false]
    subst z
    exact hp x y (pos_of_mul_pos_left h he.le) hy
  have hcell (z : Θ) (x : A) :
      cell p q Z z x * (-log (posterior p q Z z x) - -log (b z x)) ≤
      observed p q Z z * b z x - cell p q Z z x := by
    rcases (cell_nn p q Z z x).eq_or_lt with h|h
    · rw [← h,zero_mul,sub_zero]
      exact mul_nonneg (observed_nn _ _ _ _) (hb z x)
    have ho := h.trans_le (cell_le p q Z z x)
    have hh := log_ratio _ _ h.le (mul_nonneg ho.le (hb z x))
      (fun _ => mul_pos ho (hpos z x h))
    rw [log_mul ho.ne' (hpos z x h).ne'] at hh
    rw [posterior,log_div h.ne' ho.ne']
    linarith
  have h : (∑ z ∈ outcomes Z, ∑ x, cell p q Z z x *
      (-log (posterior p q Z z x) - -log (b z x))) ≤ D - 1 := by
    calc
      _ ≤ ∑ z ∈ outcomes Z, observed p q Z z * (D - 1) := by
        refine sum_le_sum fun z _ => (sum_le_sum (fun x _ => hcell z x)).trans ?_
        rw [sum_sub_distrib,← mul_sum,mul_sub,mul_one]
        exact sub_le_sub (mul_le_mul_of_nonneg_left (hs z)
          (observed_nn p q Z z)) le_rfl
      _ = _ := by rw [← sum_mul,observed_total,one_mul]
  rw [cells_sum] at h
  simp only [E_sub] at h
  unfold condH
  linarith

theorem condH_nonneg : 0 ≤ condH p q Z := by
  refine p.le_E_of_forall_le fun x _ => q.le_E_of_forall_le fun y _ => ?_
  exact neg_nonneg.mpr (log_nonpos (posterior_nn p q Z _ _) (posterior_le p q Z _ _))

theorem condH_map {Φ : Type} (Y : A → B → Φ) (f : Φ → Θ)
    (h : ∀ a b, Z a b = f (Y a b)) :
    condH p q Y ≤ condH p q Z := by
  have hh := code_bound p q Y (fun z => posterior p q Z (f z)) 1
    (fun _ => posterior_nn p q Z _) (fun x y hx hy => by
      rw [← h]
      exact posterior_pos p q Z hx hy) (fun _ => posterior_total p q Z _)
  simpa only [condH,← h,sub_self,add_zero] using hh

theorem observation_lists (T : ℕ) {ε : ℝ} (hT : 0 < (T:ℝ)) (hl : 0 < log (T:ℝ))
    (he : condH p q Z ≤ log (T:ℝ) * ε) :
    ∃ L : Θ → Finset A, (∀ z, (L z).card ≤ T) ∧
      p.E (fun x => q.E (fun y => if x ∈ L (Z x y) then (0:ℝ) else 1)) ≤ ε := by
  let L := fun z => univ.filter (fun x => 1/(T:ℝ) ≤ posterior p q Z z x)
  refine ⟨L,?_,?_⟩
  · intro z
    have hm : (L z).card * (1/(T:ℝ)) ≤ 1 := by
      calc
        _ = ∑ _ ∈ L z, 1/(T:ℝ) := by simp
        _ ≤ ∑ x ∈ L z, posterior p q Z z x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
        _ ≤ ∑ x, posterior p q Z z x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun x _ _ => posterior_nn p q Z z x)
        _ ≤ _ := posterior_total p q Z z
    rw [mul_one_div,div_le_one hT] at hm
    exact_mod_cast hm
  · have h : p.E (fun x => q.E (fun y =>
        log (T:ℝ) * (if x ∈ L (Z x y) then (0:ℝ) else 1))) ≤ condH p q Z := by
      refine p.E_mono fun x hx => q.E_mono fun y hy => ?_
      by_cases hs : x ∈ L (Z x y)
      · rw [ite_eq_left hs,mul_zero]
        exact neg_nonneg.mpr (log_nonpos (posterior_nn p q Z _ _) (posterior_le p q Z _ _))
      have hlt : posterior p q Z (Z x y) x < 1/(T:ℝ) :=
        lt_of_not_ge (fun h => hs (mem_filter.mpr ⟨mem_univ _,h⟩))
      have hlog := log_lt_log (posterior_pos p q Z hx hy) hlt
      rw [one_div,log_inv] at hlog
      rw [ite_eq_right hs,mul_one]
      linarith
    simp only [E_mul_left] at h
    exact le_of_mul_le_mul_left (h.trans he) hl

variable [Fusion A]

def state {n : ℕ} (x : A) (y : Fin n → A) : Law A := atom x * product y

/-- Uncertainty about an input given the product of n+1 independent
labels. We observe the full product law. -/
def loss (n : ℕ) : ℝ := condH p (p.samples (Fin n)) state

theorem loss_nonneg (n : ℕ) : 0 ≤ loss p n := condH_nonneg _ _ _

theorem loss_mono_step (n : ℕ) : loss p n ≤ loss p (n+1) := by
  let b := posterior p (p.samples (Fin (n+1))) state
  have he : loss p (n+1) =
      p.E fun a => p.E fun x => (p.samples (Fin n)).E fun y =>
        -log (b (state x y * atom a) x) := by
    unfold loss condH
    simp only [E_samples_succ,state,product_cons]
    rw [E_comm]
    refine p.E_congr fun a _ => p.E_congr fun x _ => E_congr _ fun y _ => ?_
    rw [mul_comm (atom a),← mul_assoc]
  rw [he]
  refine p.le_E_of_forall_le fun a ha => ?_
  have h := code_bound p (p.samples (Fin n)) state (fun z => b (z * atom a)) 1
    (fun _ => posterior_nn _ _ _ _) (fun x y hx hy => by
      rw [show state x y * atom a = state (n := n+1) x (Fin.cons a y) by
        rw [state,state,product_cons,mul_comm (atom a),mul_assoc]]
      exact posterior_pos _ _ _ hx (p.samples_cons_pos n ha hy))
    (fun _ => posterior_total _ _ _ _)
  simpa only [loss,sub_self,add_zero] using h

theorem loss_mono : Monotone (loss p) := monotone_nat_of_le_succ (loss_mono_step p)

end LogRank.GroupEntropy
