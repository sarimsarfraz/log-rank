module

public import LogRank.ScaleTransfer.Potential

/-! Decrease of the potential on a violated level. -/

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

lemma mass_mono (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (A α : ℝ)
    (hl : l ⊆ l') (hB : 0 ≤ B) (i : c.points) :
    c.mass N Y C l' A B α i ≤ c.mass N Y C l A B α i := by
  unfold mass
  by_cases hh : (cell N C l' Z α δ (c.pointOf i)).Nonempty
  · have hh' := hh.mono (cell_subset hl)
    rw [ite_eq_left hh,ite_eq_left hh',exp_le_exp,energy,energy]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (minimum_le (cell_subset hl (minimum_mem hh))) hB) _
  rw [ite_eq_right hh]
  split <;> [exact (exp_pos _).le; exact le_rfl]

lemma potential_mono (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (A : ℝ)
    (hl : l ⊆ l') (hB : 0 ≤ B) (hα : 0 ≤ α) :
    (c.weights N Y C l' A B hα).potential ≤ (c.weights N Y C l A B hα).potential :=
  Weights.mono (c.mass_mono N Y C A α hl hB)

lemma mass_drop (hR : 0 < R) (hC : Bound C R)
    (hd : 0 < d) (hα : d ≤ α) (hB : 0 ≤ B) (hb : 1 ≤ B*(d/R)^2)
    (A : ℝ) (i : c.points)
    (hr : rejects N C α Y F (c.liftOf N C l α i)) :
    2*c.mass N Y C (addList l Y F) A B α i ≤ c.mass N Y C l A B α i := by
  by_cases hh : (cell N C (addList l Y F) Z α δ (c.pointOf i)).Nonempty
  · have hh' := hh.mono (cell_subset (old_subset _ _ _))
    have hm := minimum_rejected hR hC hd hα hh hr
    have he : 1+c.energy N Y C (addList l Y F) A B α i ≤ c.energy N Y C l A B α i := by
      unfold energy liftOf
      linarith only [mul_le_mul_of_nonneg_left hm hB,hb]
    rw [mass,mass,ite_eq_left hh,ite_eq_left hh']
    have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    exact (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans
      ((exp_add _ _).symm.le.trans (exp_le_exp.mpr he))
  rw [mass,ite_eq_right hh,mul_zero]
  exact (c.weights N Y C l A B (hd.le.trans hα)).nn i

lemma potential_drop (hR : 0 < R) (hC : Bound C R)
    (hd : 0 < d) {hα : 0 ≤ α} (ha : d ≤ α) (hB : 0 ≤ B) (hb : 1 ≤ B*(d/R)^2)
    (hr : d^2/R^2 < (c.weights N Y C l A B hα).law.prob
      (fun i => rejects N C α Y F (c.liftOf N C l α i))) :
    (c.weights N Y C (addList l Y F) A B hα).potential + d^2/R^2/2 ≤
      (c.weights N Y C l A B hα).potential :=
  (add_le_add_right (div_le_div_of_nonneg_right hr.le (by norm_num : (0:ℝ) ≤ 2)) _).trans
    (Weights.halve (w := c.weights N Y C l A B hα)
      (v := c.weights N Y C (addList l Y F) A B hα)
      (c.mass_mono N Y C A α (old_subset _ _ _) hB) (c.mass_drop hR hC hd ha hB hb A))

end Centers

end LogRank.ScaleTransfer.Coord
