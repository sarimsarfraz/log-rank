module
public import LogRank.TangentOptimize.Blocks

/-! Changes to the fit from shifting the current center and from freezing its group. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

variable {F : ∀ j, Matrix Y (A j × B j) ℝ} {b : ∀ j, A j → ℝ}
  {L : Index J → ℝ} {H Lstar : ℝ}

omit [Fintype Y] in
lemma recenter_total (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : Index J)
    (b : ∀ j, A j → ℝ) (c : A q → ℝ) (x : Slots A B → ℝ) :
    total F (pos q) (Function.update b q c) x = total F (pos q) b x := by
  rw [total_eq,total_eq]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = q
  · subst j
    simp [term]
  · simp [term,Function.update_of_ne hj]

omit [Fintype Y] in
lemma freeze_total (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : Index J)
    (b : ∀ j, A j → ℝ) (x : Slots A B → ℝ) :
    total F (pos q) b x - total F (pos q - 1) b x =
      F q *ᵥ prodVec (fstMap A B q *ᵥ x - b q) (sndMap A B q *ᵥ x) := by
  rw [total_eq,total_eq,← sum_sub_distrib,sum_eq_single q]
  · rw [term,term,ite_eq_left (le_refl _),ite_eq_right
        (show ¬ pos q ≤ pos q - 1 by have := le_pos q; omega),← mulVec_sub]
    congr 1
    ext i
    simp [prodVec,sub_mul]
  · intro j _ hj
    have hne : pos j ≠ pos q := fun he => hj (pos_inj he)
    have he : pos j ≤ pos q - 1 ↔ pos j ≤ pos q := by omega
    simp only [term,he,sub_self]
  · exact fun h => False.elim (h (mem_univ q))

lemma freeze_bound {q : Index J} (hF : Op (F q) (L q)) {x : Slots A B → ℝ}
    (hx : vnorm x ≤ H) {ρ : ℝ} (hρ : 0 < ρ) (hb : vnorm (fstMap A B q *ᵥ x - b q) ≤ 3*ρ) :
    vnorm (total F (pos q) b x - total F (pos q - 1) b x) ≤ 3*L q*H*ρ := by
  rw [freeze_total]
  refine (hF.apply _).trans ?_
  rw [vnorm_prod,show 3*L q*H*ρ = L q*(3*ρ*H) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hb (op_one (snd_op A B q) hx) (vnorm_nn _) (by positivity)) hF.nn

lemma bin.small {ρ β w : ℝ} {v : Z → ℝ} (hbin : bin ρ β w v)
    (hw : ρ ≤ w) (hρ : 0 < ρ) (hs : w ≤ 2*ρ) (hb : β ≤ 1/100) :
    vnorm v ≤ 3*ρ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [vnorm_sq]
  have h := hbin.2
  unfold radial at h
  nlinarith only [h,sq_nonneg ρ,mul_le_mul_of_nonneg_right hb (sq_nonneg w),
    pow_le_pow_left₀ (hρ.le.trans hw) hs 2]

lemma score_drop {u t t' : Y → ℝ} {δ : ℝ} (hh : vnorm (u-t) ≤ 1)
    (hδ : δ ≤ 1) (hd : vnorm (t-t') ≤ δ) :
    score u t - 2*δ ≤ score u t' := by
  rw [score_eq,score_eq,show u-t' = u-t + (t-t') by abel]
  have hδ' := (vnorm_nn _).trans hd
  have he := pow_le_pow_left₀ (vnorm_nn _)
    ((vnorm_add (u-t) (t-t')).trans (add_le_add le_rfl hd)) 2
  nlinarith only [he,hδ',mul_le_mul_of_nonneg_right hh hδ',mul_le_mul_of_nonneg_right hδ hδ']

end LogRank.TangentOptimize
