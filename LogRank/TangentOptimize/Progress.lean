module
public import LogRank.TangentOptimize.Trial

/-! The score remains positive and exceeds its absolute maximum after enough trials. -/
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

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

lemma cost : Tariff J t.Lstar t.s t.H t.R := t.costs.toTariff

lemma rad_pos (q : Index J) : 0 < t.rad q := t.cost.rad_pos (t.one q)

lemma rad_low (q : Index J) : (t.rad q)⁻¹ ≤ t.R :=
  t.cost.rad_low (t.one q) (t.cap q)

lemma kp : 0 < t.K := by linarith only [t.costs.base]

lemma dimV : (Fintype.card (Slots A B) : ℝ) ≤ t.K^(4*t.D) :=
  (slot_card (Real.rpow_pos_of_pos t.kp _).le t.dimA t.dimB).trans t.costs.dimension

lemma level_zero : t.level 0 J = t.s - debit J t.s := by simp [level]

lemma level_up (n k : ℕ) : t.level (n+1) k = t.level n k + credit t.H := by
  unfold level
  push_cast
  ring

lemma level_down (n : ℕ) (hk : 1 ≤ k) :
    t.level (n+1) (k-1) = t.level n k - 2*debit J t.s := by
  unfold level
  rw [Nat.cast_sub hk]
  push_cast
  ring

lemma lower_frame :
    t.s/2 ≤ t.s - debit J t.s - ((J:ℝ)-k)*(2*debit J t.s) := by
  have hd : 20*((J:ℝ)+1)*debit J t.s = t.s := by
    rw [debit,mul_div_cancel₀ _ (by positivity)]
  nlinarith only [hd,t.cost.pos,t.cost.debit_pos,
    mul_nonneg (Nat.cast_nonneg k) t.cost.debit_pos.le,
    mul_nonneg (Nat.cast_nonneg J) t.cost.debit_pos.le]

lemma level_low (h : J ≤ n+k) : t.s/2 ≤ t.level n k := by
  have h' : (J:ℝ) ≤ n+k := by exact_mod_cast h
  exact (t.lower_frame (k := k)).trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr h') (by unfold credit; positivity)))

lemma level_pos (h : J ≤ n+k) : 0 < t.level n k :=
  (half_pos t.cost.pos).trans_le (t.level_low h)

lemma level_high (k : ℕ) : 1/2 < t.level (attempts J t.H) k := by
  have hh := t.cost.hp
  have hc : 1 ≤ ((attempts J t.H : ℝ)+k-J)*credit t.H := by
    rw [credit,← mul_div_assoc,mul_one,one_le_div (by positivity)]
    unfold attempts
    push_cast
    linarith only [Nat.le_ceil (4*t.H^2),Nat.cast_nonneg (α := ℝ) k]
  unfold level
  linarith only [hc,t.lower_frame (k := k),t.cost.pos]

lemma stop : ¬ t.ready (attempts J t.H) := by
  rintro ⟨ν,q,b,f,h⟩
  obtain ⟨x,hx⟩ := ν.exists_pos
  have hu := t.bdd x (h.spent.ac _ hx)
  have hl := h.lower x hx
  exact (t.level_high (pos q)).not_ge (hl.trans ((objective_le (t.rad_pos q)).trans
    (baseline_le.trans (score_max hu _))))

end Trial

end LogRank.TangentOptimize
