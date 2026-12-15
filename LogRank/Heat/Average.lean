module
public import LogRank.Heat.Construct
public import LogRank.Heat.Grid
public import LogRank.Heat.Defect

/-! Dyadic time averages for the two error terms. -/

@[expose] public section
noncomputable section

namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

namespace Grid
variable (T : Grid)

/-- Bound on the averaged additivity error for a fixed shift of
initial divergence d. -/
def err (d : ℝ) : ℝ :=
  16 * (2 * √(d / (T.L * (T.A:ℝ))) + d / (T.L * (T.A:ℝ)))

theorem err_nn {d : ℝ} (hd : 0 ≤ d) : 0 ≤ T.err d := by unfold err; positivity

theorem err_mono : Monotone T.err := by
  intro a b h
  unfold err
  gcongr

theorem E_err_le {Ω : Type} [Fintype Ω] (μ : Law Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    μ.E (fun x => T.err (f x)) ≤ T.err (μ.E f) := by
  have hs := μ.E_sqrt_le (f := fun x => f x / (T.L * (T.A:ℝ)))
    (fun x => div_nonneg (hf x) T.size_pos.le)
  have he : μ.E (fun x => f x / (T.L * (T.A:ℝ))) = μ.E f / (T.L * (T.A:ℝ)) := by
    simp only [div_eq_mul_inv,E_mul_right]
  unfold err
  rw [E_mul_left,E_add,E_mul_left,he]
  rw [he] at hs
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hs zero_le_two) _) (by norm_num)

end Grid

namespace Kernel
variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η) (T : Grid)

/-- The discrete counterpart of (5). -/
theorem additivity (h : G) :
    T.law.E (fun u => η.E (W.defect (T.time u) h)) ≤ T.err (W.D 1 h) := by
  let f (u : T.Index) := W.D (T.time u) h - W.D (T.time u+1) h
  have hd := T.drop (fun n => W.D n h) (fun _ ht => W.D_nonneg ht h)
    (fun _ ht => sub_nonneg.mp (W.drop_nn ht h))
  have hs := T.law.E_sqrt_le (f := f) (fun u => W.drop_nn (T.time_pos u) h)
  refine (T.law.E_mono (g := fun u => 16 * (2 * √(f u) + f u))
    (fun u _ => W.defect_bound (T.time_pos u) h)).trans ?_
  rw [E_mul_left,E_add,E_mul_left,Grid.err]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hs.trans (sqrt_le_sqrt hd)) zero_le_two) hd) (by norm_num)

/-- The discrete counterpart of (6). -/
theorem telescoping (h : G) {m r : ℕ} (hm : 1 ≤ m) (hr : m ≤ 2^r) :
    T.law.E (fun u => W.D (T.time u) h - W.D (m*T.time u) h) ≤
      (r:ℝ) / T.L * W.D 1 h :=
  T.dilate (fun n => W.D n h) (fun _ ht => W.D_nonneg ht h)
    (fun _ _ ht hu => W.D_anti ht hu h) hm hr

theorem telescoping_clog (h : G) {m : ℕ} (hm : 1 ≤ m) :
    T.law.E (fun u => W.D (T.time u) h - W.D (m*T.time u) h) ≤
      (Nat.clog 2 m:ℝ) / T.L * W.D 1 h :=
  W.telescoping T h hm (Nat.le_pow_clog (by decide) m)

end Kernel
end LogRank.Heat
