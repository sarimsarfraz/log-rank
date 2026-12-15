module
public import LogRank.TangentQuantum.Score

/-! A finite choice of offsets for two spectral partitions. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def mesh (L x : ℝ) : ℤ := ⌊x / (L/50)⌋

lemma mesh_low {L : ℝ} (h : 0 < L) (x : ℝ) : (mesh L x : ℝ) * (L/50) ≤ x :=
  (le_div_iff₀ (by positivity : 0 < L/50)).mp (Int.floor_le _)

lemma mesh_high {L : ℝ} (h : 0 < L) (x : ℝ) :
    x < ((mesh L x : ℝ)+1) * (L/50) :=
  (div_lt_iff₀ (by positivity : 0 < L/50)).mp (Int.lt_floor_add_one _)

lemma mesh_cover {L a b : ℝ} (h : 0 < L) (hl : -L ≤ a-b) (hu : a-b ≤ 1.46 * L) :
    ∃ k : Fin 125, mesh L (a+L) = mesh L b + (k : ℤ) := by
  have hh : mesh L b ≤ mesh L (a+L) :=
    Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) (by positivity : 0 ≤ L/50))
  have ht : mesh L (a+L) - mesh L b < 125 := by
    have hg : (mesh L (a+L) : ℝ) - mesh L b < 125 := by
      apply lt_of_mul_lt_mul_right _ (le_of_lt h)
      linarith only [mesh_low h (a+L),mesh_high h b,hu,h]
    exact_mod_cast hg
  exact ⟨⟨(mesh L (a+L) - mesh L b).toNat,by omega⟩,by simp; omega⟩

lemma mesh_upper {L a : ℝ} {k : Fin 125} {j : ℤ} (h : 0 < L)
    (hc : mesh L (a+L) = j + (k : ℤ)) :
    a ≤ 1.55 * L + (j:ℝ) * (L/50) := by
  have ht := mesh_high h (a+L)
  rw [hc] at ht
  push_cast at ht
  have hk : (k.val : ℝ) < 125 := by exact_mod_cast k.isLt
  nlinarith only [ht,h,mul_lt_mul_of_pos_right hk h]

lemma offset_exists {L : ℝ} (h : 0 < L) (p : Law X) (a b : X → ℝ)
    (hg : 0.06 ≤ p.prob (fun x => -L ≤ a x - b x ∧ a x - b x ≤ 1.46*L)) :
    ∃ k : Fin 125, 0.0001 ≤ p.prob
      (fun x => mesh L (a x+L) = mesh L (b x) + (k : ℤ)) := by
  let P := fun k : Fin 125 => fun x => mesh L (a x+L) = mesh L (b x) + (k : ℤ)
  have ht : p.prob (fun x => -L ≤ a x - b x ∧ a x - b x ≤ 1.46*L) ≤
      ∑ k, p.prob (P k) := by
    simp only [Law.prob_E, ← E_finset]
    refine p.E_mono fun x _ => ?_
    split
    next h' =>
      obtain ⟨k,hk⟩ := mesh_cover h h'.1 h'.2
      refine le_trans (b := @ite ℝ (P k x) (Classical.propDecidable _) 1 0) ?_ ?_
      · simp [P,hk]
      · exact single_le_sum (f := fun i => @ite ℝ (P i x) (Classical.propDecidable _) 1 0)
          (fun i _ => by split <;> norm_num) (mem_univ k)
    · exact sum_nonneg fun _ _ => by split <;> norm_num
  by_contra! hn
  have hh := sum_le_sum (s := univ) (fun k _ => (hn k).le)
  change ∑ k, p.prob (P k) ≤ _ at hh
  rw [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul] at hh
  norm_num at hh
  linarith only [hh,ht,hg]

end LogRank.TangentQuantum
