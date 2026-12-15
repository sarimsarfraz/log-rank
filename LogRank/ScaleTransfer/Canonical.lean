module

public import LogRank.ScaleTransfer.Signed

/-! A short signed list approximates every fixed tuple in covariance. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {G : Type} [Fintype G] {Y : Gauge G} {s t : ℕ} {η : ℝ}
  {y u : Fin s → G → ℝ}

def LowError (y u : Fin s → G → ℝ) (η : ℝ) : Prop :=
  ∀ x, vnorm x ≤ 1 →
    ∑ l, ((y l-u l) ⬝ᵥ x)^2 ≤ (s:ℝ)*(2*η)

lemma LowError.full (h : LowError y u η) (x : G → ℝ) :
    ∑ l, ((y l-u l) ⬝ᵥ x)^2 ≤ (s:ℝ)*(2*η)*vnorm x^2 := by
  by_cases hx : vnorm x = 0
  · rw [vnorm_eq_zero.mp hx,vnorm_zero]
    simp
  have hh := h _ (unitReal_norm x)
  simp only [unitReal,dotProduct_smul,smul_eq_mul,mul_pow,← mul_sum,inv_pow] at hh
  rw [inv_mul_le_iff₀ (sq_pos_of_ne_zero hx),mul_comm] at hh
  exact hh

def used (Y : Gauge G) (F : Directions G t) (a : Fin s → Signs t) :=
  fun l => direction Y F (a l)

lemma canonical_aux (hy : ∀ l, Y.adm (y l)) (hη : 0 < η) (he : η ≤ 1) (t : ℕ) :
    ∃ (F : Directions G t) (a : Fin s → Signs t),
      LowError y (used Y F a) η ∨
      ∑ l, excess Y (y l) (signedSum F (a l)) ≤ (s:ℝ)*(1-t*η^2) := by
  induction t with
  | zero =>
    let F : Directions G 0 := ⟨fun _ => 0,fun _ => by rw [vnorm_zero]; exact zero_le_one⟩
    refine ⟨F,fun _ _ => true,Or.inr ?_⟩
    simpa [signedSum] using sum_le_sum (s := (univ : Finset (Fin s)))
      (fun i _ => excess_zero (hy i))
  | succ t ih =>
    obtain ⟨F,a,h⟩ := ih
    by_cases hl : LowError y (used Y F a) η
    · let h0 : vnorm (0 : G → ℝ) ≤ 1 := by rw [vnorm_zero]; exact zero_le_one
      refine ⟨prepend F 0 h0,fun l => Fin.cons true (a l),Or.inl ?_⟩
      simpa only [LowError,used,direction,signedSum_cons,smul_zero,add_zero] using hl
    have hd := h.resolve_left hl
    unfold LowError at hl
    push Not at hl
    obtain ⟨x,hx,herr⟩ := hl
    have hx' : vnorm (η • x) ≤ 1 := by
      rw [vnorm_scale,abs_of_pos hη]
      exact (mul_le_of_le_one_right hη.le hx).trans he
    choose b hb using fun l => signed_step hη (hy l) hx (signedSum F (a l))
    refine ⟨prepend F _ hx',fun l => Fin.cons (b l) (a l),Or.inr ?_⟩
    simp only [signedSum_cons]
    refine (sum_le_sum (s := univ) (fun l _ => hb l)).trans ?_
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_sum,Nat.cast_succ]
    unfold used direction at herr
    linarith only [hd,mul_lt_mul_of_pos_left herr hη]

theorem canonical_list (hy : ∀ l, Y.adm (y l)) (hη : 0 < η) (he : η ≤ 1)
    (hs : 0 < (s:ℝ)) (ht : 1 < (t:ℝ)*η^2) :
    ∃ (F : Directions G t) (a : Fin s → Signs t), LowError y (used Y F a) η := by
  obtain ⟨F,a,h⟩ := canonical_aux hy hη he t
  refine ⟨F,a,h.resolve_right fun hh => ?_⟩
  exact (mul_neg_of_pos_of_neg hs (sub_neg.mpr ht)).not_ge
    ((sum_nonneg fun l _ => excess_nn (hy l) _).trans hh)

end LogRank.ScaleTransfer.Coord
