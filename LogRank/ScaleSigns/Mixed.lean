module
public import LogRank.ScaleSigns.Rectangular
public import LogRank.ScaleModel.Regular

/-! Mean absolute and square deviations for mixed tests of arbitrary norm. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

open ScaleModel ScaleTransfer
variable {X : Type} [Fintype X] {μ ν : Law X}
  {u : X → J → ℝ} {v : X → I → ℝ} {M : Matrix I J ℝ} {a K δ : ℝ}

lemma op_unit (h : Op M r) : ∃ A, Op A 1 ∧ M = r • A := by
  rcases h.nn.eq_or_lt with he|he
  · subst r
    refine ⟨0,(Op.zero _ _).mono zero_le_one,?_⟩
    rw [zero_smul]
    apply Matrix.mulVec_injective
    funext z
    rw [zero_mulVec]
    exact vnorm_eq_zero.mp (le_antisymm (by simpa using h.apply z) (vnorm_nn _))
  · refine ⟨r⁻¹ • M,?_,by rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]⟩
    simpa only [inv_mul_cancel₀ he.ne'] using h.scale (inv_pos.mpr he).le

def test (M : Matrix I J ℝ) (v : X → I → ℝ) (u : X → J → ℝ) (x : X) :=
  v x ⬝ᵥ (M *ᵥ u x)

lemma test_bound (h : Op M r) (hv : Bdd μ v 1) (hu : Bdd μ u 1) (x) (hx : 0 < μ x) :
    |test M v u x| ≤ r := by
  have hh : Bdd μ (fun y => M *ᵥ u y) r := fun y hy => by simpa using h.eval (hu y hy)
  simpa only [test,one_mul] using hv.dot hh x hx

lemma mixed_abs (hk : 2 ≤ K) (hd : 0 < δ) (ha : δ ≤ a) (hs : 192/δ ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hm : Mixed μ K a v u)
    (hg : Change μ ν (K^(a-δ))) (h : Op M r) :
    ν.E (fun x => |test M v u x - μ.E (test M v u)|) ≤ r * (2*K^(-δ/3)) := by
  obtain ⟨A,hA,rfl⟩ := op_unit h
  have ht : Tails μ K a (test A v u) := hm A hA.small
  have hb := ht.stable_abs (fun x hx => (test_bound hA hv hu x hx).trans (by norm_num))
    hk hd ha hs hg
  have he : test (r • A) v u = fun x => r * test A v u x := by
    funext x
    rw [test,smul_mulVec,dotProduct_smul,smul_eq_mul]
    rfl
  simp only [he,Law.E_mul_left,← mul_sub,abs_mul,abs_of_nonneg h.nn]
  exact mul_le_mul_of_nonneg_left hb h.nn

lemma mixed_square (hk : 2 ≤ K) (ha : 0 < a) (hs : 192/a ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hm : Mixed μ K a v u) (h : Op M r) :
    μ.E (fun x => (test M v u x - μ.E (test M v u))^2) ≤ 4*K^(-a/3) * r^2 := by
  have ht := mixed_abs hk ha le_rfl hs hv hu hm
    (shift_zero μ (by rw [sub_self,rpow_zero]; norm_num)) h
  have hh := (μ.abs_E_le _).trans (μ.E_le_of_forall_le (test_bound h hv hu))
  have hr := h.nn
  calc
    _ ≤ μ.E (fun x => 2*r*|test M v u x - μ.E (test M v u)|) := by
      refine μ.E_mono fun x hx => ?_
      rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (by linarith only [hh,test_bound h hv hu x hx])) (abs_nonneg _)
    _ ≤ _ := by
      rw [Law.E_mul_left]
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*r)).trans_eq (by ring)

end LogRank.ScaleSigns
