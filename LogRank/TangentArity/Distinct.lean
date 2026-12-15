module
public import LogRank.TangentArity.Symmetric

/-! Words with distinct auxiliary labels contribute their full factorial weight. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I] {L : ℕ}

lemma distinct_count (d : ℕ) (hL : 0 < L) (hd : 2*d^2 ≤ L) :
    (L:ℝ)^d / 2 ≤ (L.descFactorial d:ℝ) := by
  have hp : 0 < (L:ℝ) := by positivity
  have hh : d ≤ L := by nlinarith only [hd,sq_nonneg (d-1)]
  have hb : (d:ℝ) ≤ L := by exact_mod_cast hh
  have hm : 2*(d:ℝ)^2 ≤ L := by exact_mod_cast hd
  have h' : 1/2 ≤ (1 + -(d:ℝ)/L)^d := by
    refine le_trans ?_ (one_add_mul_le_pow ((le_div_iff₀ hp).mpr (by linarith)) d)
    rw [← mul_div_assoc]
    have hw : -(1/2) ≤ (d:ℝ) * -(d:ℝ)/L := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  have h₁ := mul_le_mul_of_nonneg_left h' (pow_nonneg hp.le d)
  rw [← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ hp.ne',← sub_eq_add_neg] at h₁
  rw [div_eq_mul_one_div]
  refine h₁.trans (le_trans ?_ (Nat.cast_le.mpr (Nat.pow_sub_le_descFactorial L d)))
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hb) ((Nat.cast_sub hh).symm.le.trans
    (Nat.cast_le.mpr (by omega))) _

lemma weight_total (a : A → I) (L : ℕ) :
    (∑ b : A → Fin L, weight (fun i => (a i,b i))) ≤
      (L:ℝ)^(Fintype.card A) * (Fintype.card A).factorial := by
  refine (sum_le_sum fun b _ => weight_le (fun i => (a i,b i))).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    le_refl]

lemma distinct_weight (a : A → I) (b : A ↪ Fin L) :
    weight (fun i => (a i,b i)) = (Fintype.card A).factorial := by
  exact weight_eq _ fun _ _ h => b.injective (congrArg Prod.snd h)

lemma weight_total_lower (a : A → I) (hL : 0 < L) (hd : 2*(Fintype.card A)^2 ≤ L) :
    ((L:ℝ)^(Fintype.card A) / 2) * (Fintype.card A).factorial ≤
      ∑ b : A → Fin L, weight (fun i => (a i,b i)) := by
  let f (b : A → Fin L) := weight (fun i => (a i,b i))
  let g (b : A ↪ Fin L) := (b : A → Fin L)
  have hg : Function.Injective g := fun _ _ h => Function.Embedding.ext (congrFun h)
  have hn (b : A → Fin L) : 0 ≤ f b := Nat.cast_nonneg _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (univ.image g))
    (fun b _ _ => hn b))
  rw [sum_image hg.injOn]
  simp only [f,g,distinct_weight,sum_const,card_univ,Fintype.card_embedding_eq,
    Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (distinct_count _ hL hd) (Nat.cast_nonneg _)

end LogRank.TangentArity.Transport

