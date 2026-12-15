module
public import LogRank.TangentArity.Circle

/-! Normalized sums on each coordinate. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
  {L : ℕ} {ε : ℝ}

abbrev Grid (I : Type) (L : ℕ) := I × Fin L

def step (L : ℕ) := (√(L:ℝ):ℂ)⁻¹

lemma step_sq (L : ℕ) : ‖step L‖ ^ 2 = 1 / (L:ℝ) := by
  rw [step,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    inv_pow,sq_sqrt (Nat.cast_nonneg L),one_div]

def directions (L : ℕ) : Grid I L → I → ℂ :=
  fun u i => if u.1 = i then step L else 0

def aggregate (z : Grid I L → ℂ) (i : I) :=
  step L * ∑ l, z (i,l)

def draws (s : Site Ω) (I : Type) [Fintype I] [DecidableEq I] (L : ℕ) :=
  s.u.samples (Grid I L)

def gaussian (s : Site Ω) (z : Grid I L → Ω) : I → ℂ := aggregate (s.v ∘ z)

lemma aggregate_move (z : Grid I L → ℂ) :
    move (directions L) z = aggregate z := by
  funext i
  rw [move,aggregate,Finset.sum_apply,Fintype.sum_prod_type]
  simp only [Pi.smul_apply,smul_eq_mul,directions,mul_ite,mul_zero]
  rw [sum_eq_single i]
  · simp [mul_sum,mul_comm]
  · exact fun j _ h => by simp [h]
  · simp

lemma directions_sq (u : Grid I L) : cnorm (directions L u)^2 = 1 / (L:ℝ) := by
  rw [cnorm_sq,sum_eq_single u.1]
  · simp [directions,step_sq]
  · exact fun j _ h => by simp [directions,h.symm]
  · simp

lemma directions_budget (I : Type) [Fintype I] [DecidableEq I] (hL : 0 < L) :
    Budget (I := I) (directions L) 0 0 := by
  intro z
  rw [zero_add,zero_add,aggregate_move,cnorm_sq,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [aggregate,norm_mul,mul_pow,step_sq,one_div,inv_mul_le_iff₀ (by positivity : 0 < (L:ℝ))]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin L => (1:ℝ))
    (fun j => ‖z (i,j)‖)

theorem gaussian_concentrated (s : Site Ω) (he : 0 < ε) (he' : ε ≤ 1)
    (hL : 0 < L) (h : 16 * Fintype.card I / ε^2 ≤ (L:ℝ)) :
    Concentrated (draws s I L) (gaussian s) ε := by
  have hn : (Fintype.card (Grid I L):ℝ) * fee ε (1 / (L:ℝ)) ≤ 1 := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,fee]
    calc
      _ = (16*Fintype.card I / ε^2) / L := by field_simp
      _ ≤ _ := (div_le_one (by positivity : 0 < (L:ℝ))).mpr h
  have hw := concentrated s (directions L) he he' (fun i => (directions_sq i).le)
    (directions_budget I hL) hn
  simp only [aggregate_move] at hw
  exact hw

end LogRank.TangentArity.Transport

