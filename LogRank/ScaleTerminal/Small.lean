module
public import LogRank.ScaleTerminal.Words

/-! At bounded sizes the whole family can be replaced by constant polynomials. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {I X U : Type} [Fintype I] [Fintype X] [Fintype U]
  {μ : Law X} {F : Collection X} {n m : ℕ} {D T : ℝ}

lemma card_budget (hF : F.Valid μ T n D) (a : I → F.L) :
    Fintype.card I ≤ F.budget a := by
  calc
    _ = ∑ _ : I, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => by
      have := hF.lower (a i)
      unfold Collection.weight
      omega

lemma loss_base (m : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    (m:ℝ) * B^m ≤ wordLoss m B := by
  let R := 10*(m+1:ℝ)*(B+1)
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (zero_le_one.trans hB)
  have hR : 1 ≤ R := by unfold R; linarith only [hB,Nat.cast_nonneg (α := ℝ) m,hp]
  have hb : B ≤ R := by unfold R; linarith only [hB,Nat.cast_nonneg (α := ℝ) m,hp]
  have hm : (m:ℝ) ≤ R := by unfold R; linarith only [hB,Nat.cast_nonneg (α := ℝ) m,hp]
  refine le_trans (b := R^(m+1)) ?_ (pow_le_pow_right₀ hR (by omega))
  rw [pow_succ']
  exact mul_le_mul hm (pow_le_pow_left₀ (zero_le_one.trans hB) hb m)
    (by positivity) (zero_le_one.trans hR)

lemma variance_rank {u : X → U → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : Spread μ u a) :
    μ.E (fun x => vnorm (u x)^2) ≤ Fintype.card U*a := by
  simpa [mul_comm] using h.rank_bound ha (Op.one U)

theorem small {s : Stage} {n m : ℕ} {W δ c a b : ℝ} (h : SmallEnd s n m W δ c a b) :
    Promise s.T n m W δ c := by
  intro X _ μ F hF
  have hW := h.hw
  have hdim (i : F.L) : (Fintype.card (F.U i):ℝ) ≤ W*s.T^20 :=
    (hF.dim i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.ht
      ((hF.upper i).trans h.hn')) (by linarith only [hW]))
  obtain ⟨ν,hν,hr⟩ := refresh s.reg h.size hF.count (fun i => (hdim i).trans h.dim) hF.unit
  let v (i : F.L) := mean ν (F.u i)
  have hu (i : F.L) := (hF.unit i).shift hν
  have hv (i : F.L) : Bdd ν (fun _ => v i) 1 := fun _ _ => (hu i).mean
  have hk := s.hk0
  have he (i : F.L) : ν.E (fun x => vnorm (F.u i x-v i)) ≤
      √(W*s.T^20*(4*s.K^(-a/3))) := by
    have hi := linear_variance s.hk h.size.ha h.rate (hu i) (hr.linear i)
    refine Real.le_sqrt_of_sq_le ((E_square _ _).trans
      ((variance_rank (by positivity) hi).trans ?_))
    exact mul_le_mul_of_nonneg_right (hdim i) (by positivity)
  refine ⟨ν,Unit,inferInstance,fun i z => MvPolynomial.C (v i z),hν.mono h.cost,
    fun i z => by simp,?_⟩
  intro I J _ _ _ _ a b hab A hA
  rw [← actual_constant (W := Unit) ν A (fun i => v (a i)) (fun j => v (b j))]
  refine (actual_change ν hA (fun i => hu (a i)) (fun j => hv (a j))
    (fun i => hu (b i)) (fun j => hv (b j)) (fun i => he (a i))
    (fun j => he (b j))).trans (le_trans ?_ h.error)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hm : Fintype.card I + Fintype.card J ≤ m :=
    (add_le_add (card_budget hF a) (card_budget hF b)).trans hab
  have hl := loss_base m (le_refl (1:ℝ))
  simp only [one_pow,mul_one] at hl
  exact le_trans (by exact_mod_cast hm) hl

#print axioms small

end LogRank.ScaleTerminal
