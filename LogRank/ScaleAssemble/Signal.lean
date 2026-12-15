module
public import LogRank.ScaleAssemble.Family

/-! The residual retains the discrepancy up to the sum of the cut errors. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ} {G : J → Gauge U}

lemma Family.op (h : Family μ v u w s K a b P Q κ A F G) (hA : Op A R) :
    Op (subtractor A F) (R + Fintype.card J * P^4) := by
  have hh := Op.sum_bound (s := univ) (fun j _ => unslot_op (h j).op)
  rw [card_univ] at hh
  exact hA.sub hh

lemma common_at (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (s : X → H → ℝ) :
    common μ A v u (fun x => product (w x)) s =
    common μ (slot j A) v u (fun x => w x j) (fun x => other j (w x) (s x)) := by
  apply μ.E_congr
  intro x _
  simpa only [self_word,other] using
    regroup_real j A (w x) (w x) (s x) (prodVec (v x) (u x))

lemma common_residual (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ) (w : X → ∀ j, W j → ℝ) (s : X → H → ℝ) :
    common μ (subtractor A F) v u (fun x => product (w x)) s =
      common μ A v u (fun x => product (w x)) s -
      ∑ j, common μ (slot j (F j)) v u (fun x => w x j) (fun x => other j (w x) (s x)) := by
  have he := common_sum μ F v u (fun x => product (w x)) s
  simp_rw [← common_at]
  rw [← he]
  simp only [subtractor,common,sub_mulVec,dotProduct_sub,Law.E_sub]

lemma discrepancy_eq (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ) :
    ScaleCuts.discrepancy μ A v u w t =
      common μ A v u (fun x => product (w x)) (low t) -
      ∑ j, apart μ (slot j A) v u (fun x => w x j) (fun x => other j (w x) (low t x)) := by
  simp only [ScaleCuts.discrepancy,common,apart,other,low,regroup_real]

theorem Family.signal
    {t : X → ∀ i, S i → ℝ} {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
    {F : J → Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
    (h : Family μ v u w (low t) K a b P Q κ A F G)
    (hd : τ ≤ |ScaleCuts.discrepancy μ A v u w t|) (hk : Fintype.card J * (2*κ) ≤ τ/4) :
    3*τ/4 ≤ |common μ (subtractor A F) v u (fun x => product (w x)) (low t)| := by
  have hh : |ScaleCuts.discrepancy μ A v u w t -
      common μ (subtractor A F) v u (fun x => product (w x)) (low t)| ≤ τ/4 := by
    rw [discrepancy_eq,common_residual,sub_sub_sub_cancel_left,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun j _ => (h j).approx).trans
    rwa [sum_const,card_univ,nsmul_eq_mul]
  have ht := (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans hh)
  linarith only [hd,ht]

end LogRank.ScaleAssemble
