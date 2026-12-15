module
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite means and squared distances in real inner product spaces
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Margin
open Finset Real
open scoped Classical RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def avg (f : I → V) : V := (Fintype.card I:ℝ)⁻¹ • ∑ i, f i

lemma card_pos_real (I : Type) [Fintype I] [Nonempty I] : 0 < (Fintype.card I:ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma avg_real (f : I → ℝ) : avg f = (∑ i, f i) / (Fintype.card I:ℝ) := by
  rw [avg,smul_eq_mul,div_eq_inv_mul]

lemma avg_sum [Nonempty I] (f : I → V) : (Fintype.card I:ℝ) • avg f = ∑ i, f i := by
  rw [avg,smul_smul,mul_inv_cancel₀ (card_pos_real I).ne',one_smul]

lemma avg_const [Nonempty I] (v : V) : avg (fun _ : I => v) = v := by
  rw [avg,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (card_pos_real I).ne',one_smul]

lemma avg_comp (e : I ≃ J) (v : J → V) : avg (fun x => v (e x)) = avg v := by
  rw [avg,avg,Fintype.card_congr e,Equiv.sum_comp e v]

lemma avg_swap (v : I → J → V) :
    avg (fun i => avg (v i)) = avg (fun j => avg (fun i => v i j)) := by
  simp only [avg,← smul_sum]
  rw [sum_comm,smul_comm]

lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  rw [avg_real,avg_real]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

lemma avg_le [Nonempty I] {f : I → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) : avg f ≤ r :=
  (avg_mono h).trans_eq (avg_const _)

lemma le_avg [Nonempty I] {f : I → ℝ} {r : ℝ} (h : ∀ i, r ≤ f i) : r ≤ avg f :=
  (avg_const _).ge.trans (avg_mono h)

lemma exists_ge_avg [Nonempty I] (f : I → ℝ) : ∃ i, avg f ≤ f i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  exact ⟨i,avg_le (fun j => hi j (mem_univ _))⟩

lemma exists_le_avg [Nonempty I] (f : I → ℝ) : ∃ i, f i ≤ avg f := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
  exact ⟨i,le_avg (fun j => hi j (mem_univ _))⟩

end LogRank.Fractional.Margin

namespace LogRank.Fractional.Margin
open Finset Real
open scoped Classical RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma inner_avg (v : V) (f : I → V) :
    ⟪v, avg f⟫ = avg (fun i => ⟪v, f i⟫) := by
  rw [avg,avg,real_inner_smul_right,inner_sum,smul_eq_mul]

lemma avg_inner (f : I → V) (v : V) :
    ⟪avg f, v⟫ = avg (fun i => ⟪f i, v⟫) := by
  rw [avg,avg,real_inner_smul_left,sum_inner,smul_eq_mul]

lemma norm_smul_sq (c : ℝ) (v : V) : ‖c • v‖^2 = c^2 * ‖v‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

lemma distance_drop {u v : V} {N c : ℝ} (hu : ‖u‖^2 ≤ N) (hc : 0 ≤ c)
    (he : c*N ≤ ⟪u,v⟫) : ‖v - c • u‖^2 + c^2*N ≤ ‖v‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm u v,norm_smul_sq]
  nlinarith only [mul_le_mul_of_nonneg_left he hc,mul_le_mul_of_nonneg_left hu (sq_nonneg c)]

lemma inner_lower_bound {u v : V} {N c : ℝ} (hu : ‖u‖^2 ≤ N) (hc : 0 ≤ c)
    (he : c*N ≤ ⟪u,v⟫) : c^2*N ≤ ‖v‖^2 :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (distance_drop hu hc he)

lemma variance_identity [Nonempty I] (f : I → V) :
    ∑ i, ‖f i - avg f‖^2 = ∑ i, ‖f i‖^2 - (Fintype.card I:ℝ) * ‖avg f‖^2 := by
  simp_rw [norm_sub_sq_real]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_inner,
    ← avg_sum f,real_inner_smul_left,real_inner_self_eq_norm_sq,sum_const,card_univ,nsmul_eq_mul]
  ring

lemma avg_norm_sq [Nonempty I] (f : I → V) {N : ℝ} (hf : ∀ i, ‖f i‖^2 ≤ N) :
    ‖avg f‖^2 ≤ N := by
  have h := (sum_nonneg (s := univ) (fun i _ => sq_nonneg ‖f i - avg f‖))
  rw [variance_identity] at h
  refine le_of_mul_le_mul_left ?_ (card_pos_real I)
  exact (sub_nonneg.mp h).trans
    ((sum_le_sum (fun i _ => hf i)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))

lemma avg_difference [Nonempty I] (f : I → V) :
    ∑ i, (f i - avg f) = 0 := by
  rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,avg_sum,sub_self]

end LogRank.Fractional.Margin
