module

public import LogRank.ScaleTransfer.ReadsTensor

/-!
# Regrouping the factors in an empirical mean

The bound depends on the total multiplicity, uniformly over the lists
of observations. The perturbation of an average is treated separately.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {X H U : Type} [Fintype H] [Fintype U] {v : X → H → ℂ} {p : X → ℂ}
  {A : X → U → ℂ} {L m k j : ℕ} {D : Set (H → ℂ)} {C : ℝ}

def counts (a : Fin m → Fin L) (i : Fin L) :=
  (univ.filter fun r => a r = i).card

lemma sum_counts (a : Fin m → Fin L) : ∑ i, counts a i = m := by
  have h := Finset.sum_fiberwise univ a (fun _ => 1 : Fin m → ℕ)
  simpa only [counts,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,Nat.cast_id] using h

lemma prod_counts (a : Fin m → Fin L) (f : Fin L → ℂ) :
    (∏ i, f i ^ counts a i) = ∏ r, f (a r) := by
  rw [← Finset.prod_fiberwise univ a (fun r => f (a r))]
  refine prod_congr rfl fun i _ => ?_
  rw [counts,← prod_const]
  exact prod_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]

lemma prod_sum_expansion (m : ℕ) (f : Fin L → ℂ) :
    (∑ i, f i)^m = ∑ a : Fin m → Fin L, ∏ i, f i ^ counts a i := by
  simpa only [prod_const,card_univ,Fintype.card_fin,prod_counts] using
    (Fintype.prod_sum (fun _ : Fin m => f))

def Moment (A : X → U → ℂ) (v : X → H → ℂ) (p : X → ℂ) (D : Set (H → ℂ))
    (L k : ℕ) (C : ℝ) : Prop :=
  ∀ d : Fin L → H → ℂ, (∀ i, d i ∈ D) → ∀ m, m ≤ k →
    ∀ r : Fin L → ℕ, (∑ i, r i) = m →
    Reads A (fun x => pw (k-m) (v x)) (fun x => p x * ∏ i, (v x ⬝ᵥ d i) ^ r i)
      (C * 2^m)

lemma Moment.avg (h : Moment A v p D L k C) (hL : 0 < (L:ℝ))
    {d : Fin L → H → ℂ} (hd : ∀ i, d i ∈ D) (hm : m ≤ k) :
    Reads A (fun x => pw (k-m) (v x)) (fun x => p x * (v x ⬝ᵥ avg d)^m) (C * 2^m) := by
  have ha := Reads.sum (univ : Finset (Fin m → Fin L))
    (f := fun a x => p x * ∏ i, (v x ⬝ᵥ d i) ^ counts a i) (r := fun _ => C * 2^m)
    (fun a _ => h d hd m hm _ (sum_counts a))
  have hb := ha.scale ((((L:ℝ)⁻¹:ℝ):ℂ)^m)
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),
    sum_const,card_univ,Fintype.card_pi_const,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hL.ne')] at hb
  refine hb.congr fun x => ?_
  rw [Coord.avg,dotProduct_smul,dotProduct_sum,smul_eq_mul,mul_pow,prod_sum_expansion,
    ← mul_sum,mul_left_comm]


lemma Moment.thick (h : Moment A v p D L k C) (hL : 0 < (L:ℝ)) (hC : 0 ≤ C)
    {y : H → ℂ} (hy : y ∈ Coord.thick L D) (hj : j ≤ k) :
    Reads A (fun x => pw (k-j) (v x)) (fun x => p x * (v x ⬝ᵥ y)^j) (C * 3^j) := by
  obtain ⟨d,hd,hy⟩ := hy
  let u := y-Coord.avg d
  have hu : cnorm u ≤ 1 := hy.trans (by norm_num)
  let f := fun m x => (j.choose m:ℂ) * ((p x * (v x ⬝ᵥ Coord.avg d)^m) * (v x ⬝ᵥ u)^(j-m))
  let r := fun m => C * (2^m * (1:ℝ)^(j-m) * (j.choose m:ℝ))
  have hall : ∀ m ∈ range (j+1), Reads A (fun x => pw (k-j) (v x)) (f m) (r m) := by
    intro m hm
    have hle : m ≤ j := by rw [mem_range] at hm; omega
    have ha := h.avg hL hd (hle.trans hj)
    rw [show k-m = (j-m)+(k-j) by omega] at ha
    have hb := (ha.prepend (by positivity) u).scale (j.choose m : ℂ)
    apply hb.mono
    rw [Complex.norm_natCast]
    unfold r
    calc
      _ ≤ (j.choose m:ℝ) * (C*2^m * (1:ℝ)^(j-m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (cnorm_nn _) hu _) (by positivity)) (by positivity)
      _ = _ := by ring
  have hsum := Reads.sum _ hall
  rw [show (∑ m ∈ range (j+1), r m) = C * 3^j by
    unfold r
    rw [← mul_sum,← add_pow]
    norm_num] at hsum
  refine hsum.congr fun x => ?_
  have he : v x ⬝ᵥ y = v x ⬝ᵥ Coord.avg d + v x ⬝ᵥ u := by
    rw [← dotProduct_add]
    unfold u
    rw [add_sub_cancel]
  rw [he,add_pow,mul_sum]
  exact sum_congr rfl fun m _ => by unfold f; ring

lemma Moment.raw [Fintype X] {c : X → ℂ} (h : Moment A v p D L k C) (hL : 0 < (L:ℝ))
    (hC : 0 ≤ C) (hc : C * 3^k ≤ 4^k) (hn : cnorm (mix c A) ≤ 1) :
    Raw D L k v (fun x => c x * p x) := by
  intro j hj y hy
  have hh := h.thick hL hC hy hj
  have hp : 0 ≤ C * 3^j := by positivity
  have hbound := hh.bound hp c
  refine le_trans ?_ ((hbound.trans (mul_le_of_le_one_right hp hn)).trans ?_)
  · simp only [level,partialPower,copies,mul_assoc,le_refl]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hC).trans hc

end LogRank.ScaleTransfer.Coord
