module
public import LogRank.DyadicNoise.Minimum

/-!
# Translation directions and convolution

The derivative of a walk of length t is t times the translated
difference of that walk. Both signs of the displacement are admissible
near a strictly positive law.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]
open Filter Topology

def velocity (w : Law G) (b z : G) := w.shift b z - w z

lemma velocity_sum (w : Law G) (b : G) : ∑ z, velocity w b z = 0 := by
  simp [velocity, sum_sub_distrib, Law.total]

lemma velocity_test (w : Law G) (b : G) (f : G → ℝ) :
    ∑ z, velocity w b z * f z = w.E (fun z => f (z+b) - f z) := by
  rw [E_sub, ← E_shift]
  simp only [velocity, sub_mul, sum_sub_distrib, E]

lemma velocity_left (w v : Law G) (b z : G) :
    ∑ y, velocity w b y * v (z-y) = velocity (w ⊛ v) b z := by
  simp only [velocity, sub_mul, sum_sub_distrib]
  rw [← shift_conv]
  rfl

lemma velocity_right (w v : Law G) (b z : G) :
    ∑ y, w y * velocity v b (z-y) = velocity (w ⊛ v) b z := by
  simp only [velocity, mul_sub, sum_sub_distrib]
  rw [← conv_shift]
  rfl

def path (w : Law G) (b : G) (t : ℝ) (z : G) := w z + t * velocity w b z

lemma path_total (w : Law G) (b : G) (t : ℝ) : ∑ z, path w b t z = 1 := by
  simp only [path, sum_add_distrib, ← mul_sum, velocity_sum, mul_zero, add_zero, Law.total]

lemma path_zero (w : Law G) (b : G) : path w b 0 = w.mass := by funext; simp [path]

structure Motion (X : ℝ → G → ℝ) (w : Law G) (b : G) (c : ℝ) : Prop where
  at_zero : X 0 = w.mass
  diff (z : G) : HasDerivAt (fun t => X t z) (c * velocity w b z) 0

lemma path_motion (w : Law G) (b : G) : Motion (path w b) w b 1 := by
  refine ⟨path_zero w b, fun z => ?_⟩
  exact ((hasDerivAt_id' (0:ℝ)).mul_const (velocity w b z)).const_add (w z)

variable {w v p : Law G} {b : G} {X Y : ℝ → G → ℝ} {c d ε : ℝ} {N T : ℕ}

lemma Motion.conv (hx : Motion X w b c) (hy : Motion Y v b d) :
    Motion (fun t z => ∑ y, X t y * Y t (z-y)) (w ⊛ v) b (c+d) := by
  constructor
  · simp only [hx.at_zero, hy.at_zero]
    rfl
  intro z
  have h := HasDerivAt.fun_sum (u := univ) (A := fun y t => X t y * Y t (z-y))
    (fun y _ => (hx.diff y).mul (hy.diff (z-y)))
  convert h using 1
  simp only [hx.at_zero, hy.at_zero]
  calc
    _ = c * (∑ y, velocity w b y * v (z-y)) + d * (∑ y, w y * velocity v b (z-y)) := by
      rw [velocity_left, velocity_right, add_mul]
    _ = _ := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring

lemma walk_motion (w : Law G) (b : G) (n : ℕ) :
    Motion (fun t => Raw.walk (path w b t) n) (w.walk n) b n := by
  induction n with
  | zero =>
    refine ⟨rfl, fun z => ?_⟩
    rw [Nat.cast_zero, zero_mul]
    exact hasDerivAt_const (0:ℝ) ((Law.atom (0 : G)) z)
  | succ n ih =>
    rw [walk_succ, Nat.cast_succ, add_comm (n : ℝ) 1]
    exact (path_motion w b).conv ih

lemma Minimum.local (h : Minimum p w N T ε) (b : G) :
    IsLocalMin (fun t => Raw.obj p (path w b t) N T ε) 0 := by
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, 0 < path w b t z :=
    eventually_all.mpr fun z => ((path_motion w b).diff z).continuousAt.eventually
      (lt_mem_nhds (by simpa only [path_zero] using h.pos z))
  filter_upwards [hp] with t ht
  let v : Law G := ⟨path w b t, fun z => (ht z).le, path_total w b t⟩
  have hl := h.le v ht
  rw [← Raw.obj_law, ← Raw.obj_law] at hl
  rw [path_zero]
  exact hl

end LogRank.Dyadic
