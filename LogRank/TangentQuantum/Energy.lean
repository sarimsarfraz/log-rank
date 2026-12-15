module
public import LogRank.TangentQuantum.Raw

/-! Exact emission formula and an averaged bound independent of naming norms. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)


def Bands.emit (u : Signal μ U) (x : X) (a : U) (v : V) : ℝ :=
  μ.E (fun y => B.kernel u a x y * t.v y v)

lemma Bands.emit_dot (u : Signal μ U) (x : X) (a : U) (p : V → ℝ) :
    B.emit u x a ⬝ᵥ p = μ.E (fun y => B.kernel u a x y * (t.v y ⬝ᵥ p)) := by
  simp only [dotProduct,emit,← Law.E_mul_right,Finset.mul_sum,E_finset,mul_assoc]

lemma Bands.emit_axis (u : Signal μ U) (x : X) (a : U) (i : V) :
    B.emit u x a ⬝ᵥ axis t i =
      ∑ j, wave s j x * (B.bridge u i (a,j) * √(mass t i)) := by
  rw [B.emit_dot,B.kernel_coef]
  refine sum_congr rfl fun j _ => ?_
  rw [mulVec_apply,dotProduct]
  simp [coef_dot,axis_orth,mul_ite]

lemma Bands.bridge_energy (u : Signal μ U) (hd : 0 < d) (hm : 0 < M)
    (a : U) (i : V) (j : S) :
    (B.bridge u i (a,j) * √(mass t i))^2 ≤ M/d * edge t s u i j a ^ 2 := by
  rw [B.bridge_entry]
  split
  next h =>
    obtain ⟨r,hr,hj⟩ := h
    have hp := B.rpos hj
    have ht := (B.mass_le hd hr).trans
      (mul_le_mul_of_nonneg_left (B.lower r j hj) (by positivity))
    rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt (mass_nn t i),Real.sq_sqrt hp.le,
      mul_comm _ (mass t i), ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr ht) (sq_nonneg _)
  · rw [zero_mul]
    exact (by norm_num : (0:ℝ)^2 = 0).le.trans (by positivity)

lemma Bands.emit_energy (hd : 0 < d) (hm : 0 < M) (h : Lift t s u J) :
    μ.E (fun x => ∑ a, vnorm (B.emit u x a) ^ 2) ≤ M/d := by
  have he (a : U) (i : V) :
      μ.E (fun x => (B.emit u x a ⬝ᵥ axis t i)^2) ≤
        M/d * ∑ j, edge t s u i j a ^ 2 := by
    simp only [emit_axis]
    rw [Finset.mul_sum]
    exact (synthesis_energy s _).trans (sum_le_sum fun j _ => B.bridge_energy u hd hm a i j)
  simp only [vnorm_sq, ← axis_parseval t, E_finset]
  refine (sum_le_sum fun a _ => sum_le_sum fun i _ => he a i).trans_eq ?_
  simp only [← Finset.mul_sum]
  rw [sum_comm]
  have ht : ∑ i, ∑ a, ∑ j, edge t s u i j a ^ 2 = 1 := by
    refine Eq.trans ?_ h.total
    exact sum_congr rfl fun _ _ => sum_comm
  rw [ht,mul_one]

end LogRank.TangentQuantum
