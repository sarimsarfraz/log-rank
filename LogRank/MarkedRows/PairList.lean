module
public import LogRank.MarkedRows.Loss

/-!
# Short pair lists on each sum

The one-step decoder turns the listed first letter into a listed
ordered pair. An explicit sum check removes malformed predictions.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law MonoidRows Finset Real
open Stretched (small prob_or)
open scoped Classical

variable {A : Type} [Fintype A] [AddCommMonoid A] {η : Law A} {d D : ℕ} {K : ℝ}

theorem pair_list (hd : 1 ≤ d) (hD : D = 10^11*d)
    (hK : 10^15*(D:ℝ)^2 ≤ log K) (hk : 1 ≤ K)
    (hs : small η K d) (hb : MonoidHeat.ShortBound η K d) (hdec : Decoder η K) :
    ∃ B : A → Finset (A × A), PairList η K D B := by
  have hD1 : (D:ℝ) = 10^11 * (d:ℝ) := by rw [hD]; push_cast; norm_num
  have hd1 : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have ht : Length d D (Fintype.card (Fin 2)) K := by
    rw [Fintype.card_fin]
    refine ⟨hd,hD,hK,hk,by decide,?_⟩
    push_cast
    linarith only [hD1,hd1,add_one_le_exp (10^6*(D:ℝ))]
  obtain ⟨book,hc,he⟩ := total_list ht hs hb (0 : Fin 2)
  obtain ⟨dec,hdec⟩ := hdec 1 (by rw [Nat.cast_one]; exact one_le_pow₀ hk)
  rw [MonoidHeat.walk_one] at hdec
  let B (z : A) := ((book z).image (fun a => (a,dec a z))).filter (fun p => p.1+p.2=z)
  refine ⟨B,fun _ _ h => (mem_filter.mp h).2,fun z => ?_,?_⟩
  · refine (Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)).trans
      ((hc z).trans (exp_le_exp.mpr ?_))
    rw [Fintype.card_fin]
    push_cast
    have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2*2)
    refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 10000 * (d:ℝ))).trans ?_
    linarith only [hD1,hd1]
  let μ := η.joint fun _ => η
  have hm : μ.prob (fun z => z.1 ∉ book (z.1+z.2)) ≤ 2 * K ^ (-(1/100:ℝ)) := by
    rw [prob_E] at he
    rw [E_one_sum η (0 : Fin 2)
      (fun a z => @ite ℝ (a ∉ book z) (Classical.propDecidable _) 1 0),Fintype.card_fin,
      show 2-1=1 by rfl,MonoidHeat.walk_one] at he
    rw [prob_E,E_joint]
    exact he
  have hn : μ.prob (fun z => dec z.1 (z.1+z.2) ≠ z.2) ≤ K ^ (-(1/100:ℝ)) := by
    rw [prob_E,E_joint]
    simp only [prob_E] at hdec
    exact hdec.trans (rpow_le_rpow_of_exponent_le hk (by norm_num))
  rw [show 3 * K ^ (-(1/100:ℝ)) = 2 * K ^ (-(1/100:ℝ)) + K ^ (-(1/100:ℝ)) by ring]
  refine (μ.prob_mono ?_).trans ((prob_or _ _ _).trans (add_le_add hm hn))
  intro z hz
  by_contra! h
  apply hz
  exact mem_filter.mpr ⟨mem_image.mpr ⟨z.1,h.1,Prod.ext rfl h.2⟩,rfl⟩

end LogRank.MarkedRows
