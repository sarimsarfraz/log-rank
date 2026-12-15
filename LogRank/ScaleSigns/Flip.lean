module
public import LogRank.ScaleSigns.Spectral

/-! Uniform finite sign flips and the exact scalar second moment. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

abbrev signs (S : Type) [Fintype S] := Law.uniform (S → Bool)

def turn (s : S) (b : S → Bool) : S → Bool :=
  fun t => if t = s then !(b t) else b t

omit [Fintype S] in
lemma turn_invol (s : S) : Function.Involutive (turn s) := by
  intro b
  funext t
  by_cases h : t = s <;> simp [turn,h]

lemma E_turn (s : S) (g : (S → Bool) → ℝ) :
    (signs S).E (fun b => g (turn s b)) = (signs S).E g := by
  simp only [signs,Law.uniform_E]
  exact congrArg (· / (Fintype.card (S → Bool) : ℝ)) (Equiv.sum_comp (turn_invol s).toPerm g)

def coin (s : S) (b : S → Bool) : ℝ := if b s then 1 else -1

omit [Fintype S] in
lemma coin_sq (s : S) (b : S → Bool) : coin s b ^ 2 = 1 := by
  cases h : b s <;> simp [coin,h]

omit [Fintype S] in
lemma coin_turn (s : S) (b : S → Bool) : coin s (turn s b) = -coin s b := by
  cases h : b s <;> simp [turn,coin,h]

lemma E_diff (s : S) (g : (S → Bool) → ℝ) :
    (signs S).E (fun b => coin s b * (g b - g (turn s b))) =
      2 * (signs S).E (fun b => coin s b * g b) := by
  have h := E_turn s (fun b => coin s b * g b)
  simp only [coin_turn,neg_mul] at h
  simp only [mul_sub,Law.E_sub]
  have he : (signs S).E (fun b => coin s b * g (turn s b)) =
      - (signs S).E (fun b => coin s b * g b) := by
    conv_rhs => rw [← h]
    simp [Law.E]
  rw [he]
  ring

def series {V : Type} [AddCommGroup V] [Module ℝ V] (F : S → V) (b : S → Bool) :=
  ∑ s, coin s b • F s

lemma series_diff {V : Type} [AddCommGroup V] [Module ℝ V] (F : S → V) (b : S → Bool) (s : S) :
    series F b - series F (turn s b) = (2*coin s b) • F s := by
  rw [series,series,← sum_sub_distrib,sum_eq_single s]
  · rw [coin_turn,← sub_smul,sub_neg_eq_add,two_mul]
  · intro t _ ht
    simp [coin,turn,ht]
  · simp

lemma E_coord (a : S → ℝ) (s : S) :
    (signs S).E (fun b => coin s b * series a b) = a s := by
  have h := E_diff s (series a)
  have hf : ∀ b, coin s b * (series a b - series a (turn s b)) = 2 * a s := by
    intro b
    rw [series_diff,smul_eq_mul]
    calc
      _ = 2 * coin s b ^ 2 * a s := by ring
      _ = _ := by rw [coin_sq,mul_one]
  simp only [hf,Law.E_const] at h
  linarith

theorem E_square (a : S → ℝ) :
    (signs S).E (fun b => (∑ s, coin s b * a s) ^ 2) = ∑ s, a s ^ 2 := by
  have h : ∀ b, (∑ s, coin s b * a s)^2 = ∑ s, coin s b * series a b * a s := by
    intro b
    rw [sq,Finset.sum_mul]
    exact sum_congr rfl fun s _ => by simp only [series,smul_eq_mul]; ring
  simp only [h]
  rw [Law.E_sum _ (fun s b => coin s b * series a b * a s)]
  simp only [Law.E_mul_right,E_coord,sq]

end LogRank.ScaleSigns
