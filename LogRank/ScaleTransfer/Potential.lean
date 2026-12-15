module

public import LogRank.ScaleTransfer.Lifts

/-!
# Gibbs weights on feasible lifts

The reward of a center is independent of the list. The penalty for
the lift is monotone under the addition of tests. Entropy bounds its
effect on the expected reward without a separate tail estimate.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


namespace Centers

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {x v : H → ℝ} {y : G → ℝ}
  {R α δ A B T d : ℝ} {t : ℕ} {F : Directions G t}
variable (c : Centers Z δ T)

def pointOf (i : c.points) : H → ℝ := i.val.val

def liftOf (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (α : ℝ) (i : c.points) :=
  minimum N C l Z α δ (c.pointOf i)

def energy (N : Gauge (∀ j, W j)) (Y : Gauge G) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (A B α : ℝ) (i : c.points) :=
  A * reward Y Z (c.pointOf i) - B * vnorm (c.liftOf N C l α i)^2

def mass (N : Gauge (∀ j, W j)) (Y : Gauge G) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (A B α : ℝ) (i : c.points) :=
  if (cell N C l Z α δ (c.pointOf i)).Nonempty then exp (c.energy N Y C l A B α i) else 0

lemma lift_norm (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (α : ℝ) (i : c.points) :
    vnorm (c.liftOf N C l α i) ≤ 1 := minimum_norm _ _ _ _ _ _ _

lemma mass_pos (i : c.points) : 0 < c.mass N Y C l A B α i ↔
    (cell N C l Z α δ (c.pointOf i)).Nonempty := by
  unfold mass
  split <;> simp_all only [exp_pos,lt_self_iff_false]

lemma log_mass {i : c.points} (hi : 0 < c.mass N Y C l A B α i) :
    log (c.mass N Y C l A B α i) = c.energy N Y C l A B α i := by
  rw [mass,ite_eq_left ((c.mass_pos i).mp hi),log_exp]

def weights (N : Gauge (∀ j, W j)) (Y : Gauge G) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (A B : ℝ) (hα : 0 ≤ α) : Weights c.points where
  val := c.mass N Y C l A B α
  nn i := by unfold mass; split <;> [exact (exp_pos _).le; exact le_rfl]
  positive := by
    have h := feasible_zero N C l hα
    obtain ⟨i,hi⟩ := c.cover 0 h.1
    exact ⟨i,(c.mass_pos _).mpr ⟨0,h,hi⟩⟩

lemma weights_pos {hα : 0 ≤ α} {i : c.points}
    (hi : 0 < (c.weights N Y C l A B hα).law i) :
    c.liftOf N C l α i ∈ cell N C l Z α δ (c.pointOf i) :=
  minimum_mem ((c.mass_pos i).mp (((c.weights N Y C l A B hα).law_pos _).mp hi))

lemma lower_cell (Y : Gauge G) (A : ℝ) (hB : 0 ≤ B)
    {hα : 0 ≤ α} {i : c.points}
    (hi : (cell N C l Z α δ (c.pointOf i)).Nonempty) :
    A * reward Y Z (c.pointOf i) - B ≤ (c.weights N Y C l A B hα).potential := by
  have hp : 0 < c.mass N Y C l A B α i := (c.mass_pos i).mpr hi
  refine le_trans ?_ ((c.weights N Y C l A B hα).lower i hp)
  change _ ≤ log (c.mass N Y C l A B α i)
  rw [c.log_mass hp,energy]
  exact sub_le_sub_left (mul_le_of_le_one_right hB
    ((pow_le_pow_left₀ (vnorm_nn _) (c.lift_norm N C l α i) 2).trans_eq (one_pow _))) _

lemma potential_lower (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) :
    -B ≤ (c.weights N Y C l A B hα).potential := by
  have h := feasible_zero N C l hα
  obtain ⟨i,hi⟩ := c.cover 0 h.1
  have hm := c.lower_cell (N := N) (C := C) (l := l) (hα := hα) (i := i) Y A hB ⟨0,h,hi⟩
  linarith only [hm,mul_nonneg hA (reward_nn Y Z (c.pointOf i))]

lemma potential_upper (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hz : vnorm Z ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) :
    (c.weights N Y C l A B hα).potential ≤ A*R + T := by
  refine le_trans ((c.weights N Y C l A B hα).upper_const (b := A*R) ?_)
    (add_le_add_right c.count _)
  intro i hi
  have he := c.log_mass (N := N) (Y := Y) (C := C) (l := l)
    (A := A) (B := B) (α := α) (i := i) hi
  refine he.le.trans ?_
  exact (sub_le_self _ (mul_nonneg hB (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (reward_bound Y hz i.val.property)) hA)

lemma top_lower (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) :
    A * (topValue N Y C l Z α - δ) - B ≤ (c.weights N Y C l A B hα).potential := by
  let x := topInput N Y C l Z α
  have hx := top_feasible N Y C l Z hα
  obtain ⟨i,hi⟩ := c.cover x hx.1
  have hm := c.lower_cell (N := N) (C := C) (l := l) (hα := hα) (i := i) Y A hB ⟨x,hx,hi⟩
  have he := (abs_le.mp (reward_close Y hi)).2
  refine le_trans ?_ hm
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by
    change reward Y Z x - δ ≤ reward Y Z i.val.val
    linarith only [he]) hA) _

lemma top_upper (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) :
    (c.weights N Y C l A B hα).potential ≤
      A * ((c.weights N Y C l A B hα).law.E
        (fun i => reward Y Z (c.liftOf N C l α i)) + δ) + T := by
  let w := c.weights N Y C l A B hα
  have he (i : c.points) (hi : 0 < w.val i) :
      log (w.val i) ≤ A * (reward Y Z (c.liftOf N C l α i) + δ) := by
    change 0 < c.mass N Y C l A B α i at hi
    have hf := ((c.weights N Y C l A B hα).law_pos i).mpr hi
    have hh := (abs_le.mp (reward_close Y (c.weights_pos hf).2)).1
    refine (c.log_mass hi).le.trans ?_
    rw [energy]
    exact (sub_le_self _ (mul_nonneg hB (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hh]) hA)
  have hh := w.upper he
  rw [Law.E_mul_left,Law.E_add,Law.E_const] at hh
  exact hh.trans (add_le_add_right c.count _)

lemma close_reward (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hA : 0 < A) (hB : 0 ≤ B) (hα : 0 ≤ α)
    (h : B+T ≤ A*δ) :
    topValue N Y C l Z α - 3*δ ≤ (c.weights N Y C l A B hα).law.E
      (fun i => reward Y Z (c.liftOf N C l α i)) := by
  apply le_of_mul_le_mul_left _ hA
  linarith only [c.top_lower N Y C l hA.le hB hα,c.top_upper N Y C l hA.le hB hα,h]

end Centers

end LogRank.ScaleTransfer.Coord
