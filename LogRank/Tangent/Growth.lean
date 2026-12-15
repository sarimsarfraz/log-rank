module
public import LogRank.Tangent.Limit

/-! Exact geometric growth from the two-copy tangent inequality. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X]


omit [Fintype X] in
lemma mask_add (w : X → ℝ) (A B : Mat X) :
    mask w (A+B) = mask w A + mask w B := by
  ext i j
  simp only [mask_apply,Matrix.add_apply,mul_add,add_mul]

omit [Fintype X] in
lemma mask_scale (w : X → ℝ) (c : ℝ) (A : Mat X) :
    mask w (c • A) = c • mask w A := by
  ext i j
  simp only [mask_apply,Matrix.smul_apply,smul_eq_mul]
  ring

omit [Fintype X] in
lemma axis_power (w : X → ℝ) (n : ℕ) :
    pwr (projector w) n = projector (fun i => w i ^ n) := by
  ext i j
  rw [pwr_apply,projector,vecMulVec_apply,mul_pow]
  rfl

omit [Fintype X] in
lemma axis_mask (w : X → ℝ) (A : Mat X) :
    projector w ⊙ A = mask w A := by
  ext i j
  rw [hadamard_apply,projector,vecMulVec_apply,mask_apply]
  ring

def geom (a : ℝ) (n : ℕ) := ∑ k ∈ range (n+1), (1+a)^k

lemma geom_zero (a : ℝ) : geom a 0 = 1 := by simp [geom]

lemma geom_pos {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 < geom a n :=
  geom_sum_pos (by positivity) n.succ_ne_zero

lemma geom_step (a : ℝ) (n : ℕ) : geom a (n+1) = (1+a) * geom a n + 1 := geom_sum_succ

lemma geom_formula {a : ℝ} (ha : 0 < a) (n : ℕ) :
    geom a n = ((1+a)^(n+1)-1)/a := by
  unfold geom
  rw [geom_sum_eq (by linarith : 1+a ≠ 1),add_sub_cancel_left]

lemma growth_step {A B : Mat X} {a t : ℝ} (ht : 0 ≤ t)
    (h : Dom (a • (A ⊙ B)) (B ⊙ B)) :
    Dom (A ⊙ (A + ((1+a)*t+1) • B)) ((A + t • B) ⊙ (A+B)) := by
  intro v
  have hh := h v
  rw [quad_smul] at hh
  rw [hadamard_add,hadamard_smul,add_hadamard,smul_hadamard,hadamard_add,hadamard_add,
    hadamard_comm B A]
  simp only [quad_plus,quad_smul]
  linarith [mul_le_mul_of_nonneg_left hh ht]

lemma growth {A B K : Mat X} {a : ℝ} (ha : 0 ≤ a)
    (hA : A.PosSemidef) (hK : K.PosSemidef) (he : A+B = K)
    (h : Dom (a • (A ⊙ B)) (B ⊙ B)) (n : ℕ) :
    Dom (pwr A n ⊙ (A + geom a n • B)) (pwr K (n+1)) := by
  induction n with
  | zero =>
    rw [geom_zero,one_smul,he,pwr_one]
    have hr : pwr A 0 ⊙ K = K := by ext; rw [hadamard_apply,pwr_apply,pow_zero,one_mul]
    rw [hr]
    exact Dom.refl _
  | succ n ih =>
    have hs := (growth_step (geom_pos ha n).le h).pair_left (pwr_psd hA n)
    rw [← hadamard_assoc,he,← hadamard_assoc] at hs
    rw [geom_step]
    rw [pwr_add A n 1,pwr_one,pwr_add K (n+1) 1,pwr_one]
    exact hs.trans (ih.pair_right hK)

namespace Cloud
variable (D : Cloud X)

/-- A local two-copy hypothesis on the residual Gram matrix. The integer
d bounds the tangent dimension, typically one less than ambient dimension. -/
structure Growth (d : ℕ) (a : ℝ) : Prop where
  perp_psd : ∀ z, (D.perp z).PosSemidef
  rank : ∀ z, (D.perp z).rank ≤ d
  test : ∀ z, Dom (a • (D.axis z ⊙ D.perp z)) (D.perp z ⊙ D.perp z)

variable {D} {d : ℕ} {a : ℝ} [DecidableEq X]

theorem Growth.block_one (h : D.Growth d a) (ha : 0 ≤ a)
    (p : Law X) (n : ℕ) (z : X) :
    ov (D.state p (n+1)) (D.block p z n 1) ≤ 1 + d / geom a n := by
  let ρ := D.state p (n+1)
  let A := mask (weights p) (pwr (D.axis z) (n+1))
  let B := mask (weights p) (pwr (D.axis z) n ⊙ D.perp z)
  have ha' : A.PosSemidef := mask_psd _ (pwr_psd (D.axis_psd _) _)
  have hb : B.PosSemidef := mask_psd _ (pair_psd (pwr_psd (D.axis_psd _) _) (h.perp_psd _))
  have hrA : A.rank ≤ 1 := by
    apply (rank_mask _ _).trans
    rw [axis,axis_power]
    exact rank_vecMulVec_le _ _
  have hrB : B.rank ≤ d := by
    apply (rank_mask _ _).trans
    rw [axis,axis_power,axis_mask]
    exact (rank_mask _ _).trans (h.rank _)
  have hsplit (t : ℝ) :
      mask (weights p) (pwr (D.axis z) n ⊙ (D.axis z + t • D.perp z)) = A + t • B := by
    unfold A B
    rw [hadamard_add,hadamard_smul,mask_add,mask_scale,pwr_add (D.axis z) n 1,pwr_one]
  have hdom : Dom (A + geom a n • B) ρ.A := by
    rw [← hsplit]
    exact (growth ha (D.axis_psd _) D.psd (D.rebuild _) (h.test _) n).mask _
  have hg := geom_pos ha n
  have hA : ov ρ A ≤ 1 := by
    refine (ov_rank ρ ha' (fun v => le_trans ?_ (hdom v))).trans (by exact_mod_cast hrA)
    rw [quad_plus]
    exact le_add_of_nonneg_right (quad_nonneg (hb.smul hg.le) _)
  have hB : ov ρ B ≤ d / geom a n := by
    rw [le_div_iff₀ hg,mul_comm,← ov_scale]
    refine (ov_rank ρ (hb.smul hg.le) (fun v => le_trans ?_ (hdom v))).trans ?_
    · rw [quad_plus]
      exact le_add_of_nonneg_left (quad_nonneg ha' _)
    exact_mod_cast (rank_scale (geom a n) B).trans hrB
  have he := hsplit 1
  rw [one_smul,D.rebuild,one_smul] at he
  rw [block,pwr_one,he,ov_add]
  exact add_le_add hA hB

theorem Growth.single (h : D.Growth d a) (ha : 0 ≤ a) (p : Law X) (n : ℕ) :
    D.H p (n+1) - D.H p n ≤ log (1 + d / geom a n) := by
  have := geom_pos ha n
  exact D.step p (by positivity) (h.block_one ha p n)

end Cloud
end LogRank.Tangent
