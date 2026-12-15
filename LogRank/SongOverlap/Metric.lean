module
public import LogRank.SongOverlap.Lift

/-!
# Normalizing a positive definite metric

An additive update has an exact expression on the inverse metric in the
original normalized coordinates. Its relative decrease is another ridge
effect.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram.Ridge
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {D : Mat ι} {s t : ℝ}

def unit (h : D.PosDef) := (root h.posSemidef)⁻¹

def normal (h : D.PosDef) (J : Matrix X ι ℝ) := J * unit h

def info (h : D.PosDef) (J : Matrix X ι ℝ) := (normal h J)ᵀ * normal h J

omit [DecidableEq X] in
lemma info_psd (h : D.PosDef) (J : Matrix X ι ℝ) : (info h J).PosSemidef := gram_psd _

omit [DecidableEq X] in
lemma info_eq (h : D.PosDef) (J : Matrix X ι ℝ) :
    info h J = (unit h)ᵀ * (Jᵀ*J) * unit h := by
  simp only [info,normal,transpose_mul,Matrix.mul_assoc]

omit [DecidableEq X] in
lemma info_dom (h : D.PosDef) {J K : Matrix X ι ℝ} (hjk : Dom (Jᵀ * J) (Kᵀ * K)) :
    Dom (info h J) (info h K) := by
  rw [info_eq,info_eq]
  exact hjk.compress _

lemma unit_symm (h : D.PosDef) : (unit h)ᵀ = unit h := inv_symm (root_pd h)

lemma unit_square (h : D.PosDef) : unit h * (unit h)ᵀ = D⁻¹ := by
  rw [unit_symm]
  exact inv_root_mul h

lemma unit_norm (h : D.PosDef) : (unit h)ᵀ * D * unit h = 1 := inv_root_congr h

omit [DecidableEq X] in
lemma info_bound (h : D.PosDef) (hd : Dom 1 D) {J : Matrix X ι ℝ}
    (hj : Dom (Jᵀ * J) ((4:ℝ) • (1 : Mat ι))) :
    Dom (info h J) ((4:ℝ) • (1 : Mat ι)) := by
  have h' := (hj.trans (hd.scale (by norm_num : (0:ℝ) ≤ 4))).compress (unit h)
  rw [← info_eq,Matrix.mul_smul,Matrix.smul_mul,unit_norm] at h'
  exact h'

omit [DecidableEq X] in
lemma ready_transfer (h : D.PosDef) {J : Matrix X ι ℝ}
    (hh : Dom (info h J) (s • (1 : Mat ι))) : Dom (Jᵀ * J) (s • D) := by
  have hu : unit h * root h.posSemidef = 1 := left_inv (root_pd h)
  have ht : (root h.posSemidef)ᵀ * (unit h)ᵀ = 1 := by
    rw [← transpose_mul,hu,transpose_one]
  have hv := hh.compress (root h.posSemidef)
  rw [info_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,ht,Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    root_gram] at hv
  exact hv

def enlarge (D : Mat ι) (s : ℝ) (K : Matrix X ι ℝ) := D + s⁻¹ • (Kᵀ*K)

omit [DecidableEq X] [Fintype ι] [DecidableEq ι] in
lemma enlarge_pd (h : D.PosDef) (hs : 0 < s) (K : Matrix X ι ℝ) :
    (enlarge D s K).PosDef := h.add_posSemidef ((gram_psd _).smul (by positivity))

omit [DecidableEq X] in
lemma unit_enlarge (h : D.PosDef) (hs : 0 < s) (K : Matrix X ι ℝ) :
    (enlarge D s K)⁻¹ = unit h * (1 - eff s (info h K)) * (unit h)ᵀ := by
  let A := unit h
  let F := info h K
  have hi : Aᵀ * enlarge D s K * A = s⁻¹ • (reg s F) := by
    rw [enlarge,Matrix.mul_add,Matrix.add_mul]
    change (unit h)ᵀ*D*unit h + _ = _
    unfold F
    rw [unit_norm,Matrix.mul_smul,Matrix.smul_mul,reg,smul_add,smul_smul,
      inv_mul_cancel₀ hs.ne',one_smul,info_eq]
  have hv : Aᵀ * enlarge D s K * A * (1 - eff s F) = 1 := by
    rw [hi,eff_compl hs (info_psd h K),Matrix.smul_mul,Matrix.mul_smul,
      right_inv (reg_pd hs (info_psd h K)),smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  have hu : root h.posSemidef * Aᵀ = 1 := by
    rw [show A = unit h from rfl,unit_symm]
    exact right_inv (root_pd h)
  apply Matrix.inv_eq_right_inv
  change enlarge D s K * (A * (1-eff s F) * Aᵀ) = _
  calc
    _ = root h.posSemidef * (Aᵀ * enlarge D s K * A * (1-eff s F)) * Aᵀ := by
      simp only [← Matrix.mul_assoc,hu,Matrix.one_mul]
    _ = 1 := by rw [hv,Matrix.mul_one,hu]

def score (s : ℝ) (D : Mat ι) (J : Matrix X ι ℝ) :=
  (eff s (J * D⁻¹ * Jᵀ)).trace

omit [Fintype X] [DecidableEq X] in
lemma normal_square (h : D.PosDef) (J : Matrix X ι ℝ) :
    J * D⁻¹ * Jᵀ = normal h J * (normal h J)ᵀ := by
  rw [normal,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc J (unit h),unit_square]

lemma push_inv (hs : 0 < s) (B : Matrix X ι ℝ) :
    (reg s (B*Bᵀ))⁻¹ * B = B * (reg s (Bᵀ*B))⁻¹ := by
  have he : reg s (B*Bᵀ) * B = B * reg s (Bᵀ*B) := by
    simp only [reg,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
  calc
    _ = (reg s (B*Bᵀ))⁻¹ * (B * reg s (Bᵀ*B)) * (reg s (Bᵀ*B))⁻¹ := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,right_inv (reg_pd hs (gram_psd _)),Matrix.mul_one]
    _ = _ := by rw [← he,← Matrix.mul_assoc,left_inv (reg_pd hs (cogram_psd _)),Matrix.one_mul]

lemma score_eq (hs : 0 < s) (h : D.PosDef) (J : Matrix X ι ℝ) :
    score s D J = (eff s (info h J)).trace := by
  rw [score,normal_square h,eff,← Matrix.mul_assoc,push_inv hs,trace_mul_cycle,trace_mul_comm,
    info,eff]

omit [DecidableEq X] in
lemma normal_difference (hs : 0 < s) (h : D.PosDef) (J K : Matrix X ι ℝ) :
    J*D⁻¹*Jᵀ - J*(enlarge D s K)⁻¹*Jᵀ = normal h J * eff s (info h K) * (normal h J)ᵀ := by
  rw [unit_enlarge h hs,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,unit_square,
    Matrix.mul_sub,Matrix.sub_mul,sub_sub_cancel]
  simp only [normal,transpose_mul,Matrix.mul_assoc]

end LogRank.SongZhang.Gram.Ridge
