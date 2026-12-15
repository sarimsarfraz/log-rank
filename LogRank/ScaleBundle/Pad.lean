module

public import LogRank.ScaleTransfer.Bundle

/-!
# An isometric normalization for finite tuples with scalar padding
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H : Type} [Fintype H] {s : ℕ}

abbrev Space (s : ℕ) (H : Type) := (Fin s × H) ⊕ Unit

def interval (s : ℕ) := (√(s:ℝ))⁻¹

lemma interval_pos (hs : 0 < (s:ℝ)) : 0 < interval s :=
  inv_pos.mpr (sqrt_pos.mpr hs)

lemma interval_sq (s : ℕ) : interval s * interval s = (s:ℝ)⁻¹ := by
  rw [interval,← mul_inv,mul_self_sqrt (by positivity)]

lemma interval_norm (hs : 0 < (s:ℝ)) : (∑ _l : Fin s, interval s ^ 2) = 1 := by
  rw [sq,interval_sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hs.ne']

def part (x : Space s H → ℝ) (l : Fin s) (i : H) := x (.inl (l,i))

def idx (H : Type) (l : Fin s) : H ↪ Space s H where
  toFun i := .inl (l,i)
  inj' := by intro i k h; simpa using h

def project (H : Type) (l : Fin s) := ScaleTransfer.read (idx H l)

lemma project_mul (x : Space s H → ℝ) (l : Fin s) :
    project H l *ᵥ x = part x l := read_apply _ _

lemma project_bound (H : Type) [Fintype H] (l : Fin s) :
    Small (project H l) := read_small _

lemma space_sq (x : Space s H → ℝ) :
    vnorm x ^ 2 = (∑ l, vnorm (part x l) ^ 2) + x (.inr ()) ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_unique,part]
  rw [sq]

lemma parts_le {x : Space s H → ℝ} (hx : vnorm x ≤ 1) :
    (∑ l, vnorm (part x l)^2) ≤ 1 := by
  have hh := pow_le_one₀ (vnorm_nn _) hx (n := 2)
  rw [space_sq] at hh
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh

def pad (p : Fin s → H → ℝ) : Space s H → ℝ :=
  Sum.elim (fun z => interval s * p z.1 z.2) (fun _ =>
    √(1 - ∑ l, vnorm (interval s • p l)^2))

lemma part_pad (p : Fin s → H → ℝ) (l : Fin s) :
    part (pad p) l = interval s • p l := rfl

lemma pad_unit (hs : 0 < (s:ℝ)) {p : Fin s → H → ℝ} (hp : ∀ l, vnorm (p l) ≤ 1) :
    vnorm (pad p) = 1 := by
  have hr := interval_pos hs
  have hn : 0 ≤ 1 - ∑ l, vnorm (interval s • p l)^2 := by
    rw [sub_nonneg]
    refine le_trans ?_ (interval_norm hs).le
    refine sum_le_sum fun l _ => pow_le_pow_left₀ (vnorm_nn _) ?_ _
    rw [vnorm_scale,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hp l)
  apply (sq_eq_sq₀ (vnorm_nn _) zero_le_one).mp
  rw [space_sq,one_pow]
  simp only [part_pad]
  exact (congrArg ((∑ l, vnorm (interval s • p l)^2) + ·) (sq_sqrt hn)).trans
    (add_sub_cancel _ _)

lemma card_space (s : ℕ) {K D : ℝ} (hk : 2 ≤ K) (hd : 1 ≤ D)
    (hs : (s:ℝ) ≤ K) (hh : (Fintype.card H:ℝ) ≤ K^D) :
    (Fintype.card (Space s H):ℝ) ≤ K^(10*(D+1)) := by
  have h₁ : 1 ≤ K := by linarith
  have hp : 0 < K := by linarith
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  push_cast
  have hu : (s:ℝ)*Fintype.card H ≤ K^(1+D) := by
    rw [rpow_add hp,rpow_one]
    exact mul_le_mul hs hh (by positivity) hp.le
  have ht : 1 ≤ K^(1+D) := one_le_rpow h₁ (by linarith)
  refine (add_le_add hu ht).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
  rw [show K*K^(1+D) = K^(1+(1+D)) by rw [rpow_add hp (1:ℝ) (1+D),rpow_one]]
  exact rpow_le_rpow_of_exponent_le h₁ (by linarith)

end Bundle
end LogRank.ScaleTransfer.Coord
