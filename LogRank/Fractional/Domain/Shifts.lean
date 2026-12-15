module
public import LogRank.Fractional.Margin.Frame
public import LogRank.Fractional.Popular
public import LogRank.Fractional.Completion

/-!
# One shift condition controls both density and rank

Fix a specified product. Count shifts realizing it, first for each
possible first input, then for each shift. For a fixed shift the
visible first inputs inject into the set of specified products by
fixing just one visible second input.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Real
open scoped Classical

def rankCap (r : ℕ) (α : ℝ) : ℕ :=
  ⌈exp (48 * (α⁻¹)^2 * log (2 * (r:ℝ) / α))⌉₊

lemma rankCap_pos (r : ℕ) (α : ℝ) : 0 < rankCap r α := Nat.ceil_pos.mpr (exp_pos _)

namespace Frame
variable {G L : Type} [Group G] [Group L]
variable {C : Frame G L} {A B Ω : Finset G} {S : Finset L} {α : ℝ}

def Covered (C : Frame G L) (A B Ω : Finset G) (α : ℝ) (z : L) : Prop :=
  α * Ω.card ≤ ((representations A B (C.eval z)).card:ℝ) ∧
    ∀ p ∈ representations A B (C.eval z), ∀ x, p.1⁻¹ * C.row x ∈ Ω

abbrev visible (C : Frame G L) (A B : Finset G) (z x : L) (g : G) :=
  C.row x * g⁻¹ ∈ A ∧ g * C.col (x⁻¹*z) ∈ B

lemma Covered.visible_count {z : L} (h : C.Covered A B Ω α z) (x : L) :
    α * Ω.card ≤ ((Ω.filter fun g => C.visible A B z x g).card:ℝ) := by
  have he : C.row x * C.col (x⁻¹*z) = C.eval z := by rw [← eval_mul,mul_inv_cancel_left]
  refine h.1.trans (Nat.cast_le.mpr ?_)
  have hh := representation_shifts A B Ω (C.row x) (C.col (x⁻¹*z))
    (fun p hp => h.2 p (by rwa [he] at hp) x)
  rw [he] at hh
  exact hh

variable [Fintype L]

lemma visible_bound (C : Frame G L) (A B : Finset G) (z : L) (g : G) :
    (univ.filter fun x => C.visible A B z x g).card ≤ (C.pull (productSet A B)).card := by
  let X := univ.filter fun x => C.visible A B z x g
  by_cases hn : X.Nonempty
  · obtain ⟨w,hw⟩ := hn
    let y := w⁻¹*z
    have hy : g * C.col y ∈ B := (mem_filter.mp hw).2.2
    refine card_le_card_of_injOn (fun x => x*y) ?_ (mul_left_injective y).injOn
    intro x hx
    have ha : C.row x * g⁻¹ ∈ A := (mem_filter.mp hx).2.1
    have he := mul_mem_productSet ha hy
    change x*y ∈ C.pull (productSet A B)
    rw [mem_pull,eval_mul]
    simpa [mul_assoc] using he
  change X.card ≤ _
  simp [not_nonempty_iff_eq_empty.mp hn]

lemma Covered.density {z : L} (h : C.Covered A B Ω α z) (ho : Ω.Nonempty) :
    α * Fintype.card L ≤ ((C.pull (productSet A B)).card:ℝ) := by
  have he : ∑ x, (Ω.filter fun g => C.visible A B z x g).card ≤
      Ω.card * (C.pull (productSet A B)).card := by
    rw [sum_filter_swap]
    exact (sum_le_sum (fun g _ => C.visible_bound A B z g)).trans_eq
      (by rw [sum_const,smul_eq_mul])
  have he' : ∑ x, ((Ω.filter fun g => C.visible A B z x g).card:ℝ) ≤
      (Ω.card:ℝ) * (C.pull (productSet A B)).card := by exact_mod_cast he
  have hv := (sum_le_sum (s := univ) (fun x _ => h.visible_count x)).trans he'
  rw [sum_const,nsmul_eq_mul,card_univ] at hv
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (card_pos.mpr ho) : 0 < (Ω.card:ℝ))
  linarith only [hv]

variable [Fintype G]

omit [Fintype L] in
theorem local_rank (f : G → Bool) {r : ℕ} (hr : 1 ≤ r)
    (hrk : rankOn (productMatrix f) A B ≤ r)
    (ho : Ω.Nonempty) (ha : 0 < α) (ha' : α ≤ 1)
    (hc : ∀ z ∈ S, C.Covered A B Ω α z) :
    Completion.LocalRank S (fun z => sign (f (C.eval z))) (rankCap r α) := by
  intro X Y hxy
  let i : X → G := fun x => C.row x.val
  let j : Y → G := fun y => C.col y.val
  have he (x : X) (y : Y) : i x * j y = C.eval (x.val*y.val) := (C.eval_mul _ _).symm
  have hg (x : X) (y : Y) := hc _ (hxy x.val x.property y.val y.property)
  have h := product_rank_on (fun a => sign (f a)) A B Ω i j ho hr ha ha' hrk
    (fun x y => by rw [he]; exact (hg x y).1)
    (fun x y p hp => (hg x y).2 p (by rwa [he] at hp) x.val)
  simp_rw [he] at h
  let s := rankOn (products (fun z => sign (f (C.eval z)))) X Y
  change log (2 + (s:ℝ)) ≤ _ at h
  have h₁ := exp_le_exp.mpr h
  rw [exp_log (by positivity)] at h₁
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (Nat.le_ceil _))
  exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans h₁

end Frame
end LogRank.Fractional
