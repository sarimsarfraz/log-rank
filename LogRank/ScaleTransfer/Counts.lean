module

public import LogRank.ScaleTransfer.Growth

/-! Counting the logarithmic size of finite test families. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {I J : Type} [Fintype I] [Fintype J] {T : ℝ} {m n : ℕ}

def logCard (I : Type) [Fintype I] := log (2+(Fintype.card I:ℝ))

lemma logCard_nn (I : Type) [Fintype I] : 0 ≤ logCard I :=
  log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card I)])

lemma logCard_sum (I J : Type) [Fintype I] [Fintype J] :
    logCard (I ⊕ J) ≤ logCard I + logCard J := by
  simp only [logCard,Fintype.card_sum,Nat.cast_add]
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card I),
    Nat.cast_nonneg (α := ℝ) (Fintype.card J)]

lemma logCard_prod (I J : Type) [Fintype I] [Fintype J] :
    logCard (I × J) ≤ logCard I + logCard J := by
  simp only [logCard,Fintype.card_prod,Nat.cast_mul]
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card I),
    Nat.cast_nonneg (α := ℝ) (Fintype.card J)]

lemma logCard_fun (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] :
    logCard (I → J) ≤ 3 + (Fintype.card I:ℝ) * logCard J := by
  simp only [logCard,Fintype.card_fun,Nat.cast_pow]
  have hi : 1 ≤ (2+(Fintype.card J:ℝ))^Fintype.card I :=
    one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card J)])
  have hj := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    (by linarith : (Fintype.card J:ℝ) ≤ 2+Fintype.card J) (Fintype.card I)
  have he : 2 + (Fintype.card J:ℝ)^Fintype.card I ≤
      3*(2+(Fintype.card J:ℝ))^Fintype.card I := by linarith only [hi,hj]
  refine (log_le_log (by positivity) he).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_pow]
  exact add_le_add_left (log_le_self (by norm_num)) _

lemma logCard_option (I : Type) [Fintype I] : logCard (Option I) ≤ logCard I + 2 := by
  simp only [logCard,Fintype.card_option,Nat.cast_add,Nat.cast_one]
  have h : 2+((Fintype.card I:ℝ)+1) ≤ (2+(Fintype.card I:ℝ))*2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_mul (by positivity) (by norm_num)]
  exact add_le_add_right (log_le_self (by norm_num)) _

lemma logCard_le (I : Type) [Fintype I] : logCard I ≤ 2+Fintype.card I :=
  log_le_self (by positivity)

lemma card_log {I : Type} [Fintype I] [Nonempty I] :
    log (Fintype.card I) ≤ logCard I := by
  exact log_le_log (by positivity) (by linarith)

namespace Fits

lemma tiny (h : 4 ≤ T) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 4) : Fits T x 1 :=
  small (by linarith only [h]) hx (hx'.trans h)

lemma sumType (h : Fits T (logCard I) n) (k : Fits T (logCard J) m) :
    Fits T (logCard (I ⊕ J)) (max n m + 1) :=
  (h.add k).lower (logCard_nn _) (logCard_sum I J)

lemma prodType (h : Fits T (logCard I) n) (k : Fits T (logCard J) m) :
    Fits T (logCard (I × J)) (max n m + 1) :=
  (h.add k).lower (logCard_nn _) (logCard_prod I J)

lemma funType [DecidableEq I] (h : Fits T (Fintype.card I) n) (k : Fits T (logCard J) m)
    (hT : 4 ≤ T) : Fits T (logCard (I → J)) (max 1 (n+m) + 1) :=
  ((tiny hT (by norm_num : (0:ℝ)≤3) (by norm_num)).add (h.mul k)).lower
    (logCard_nn _) (logCard_fun I J)

lemma finType (h : Fits T n m) : Fits T (logCard (Fin n)) (max 1 m + 1) :=
  ((small h.base (by norm_num : (0:ℝ)≤2) h.base).add h).lower
    (logCard_nn _) (by simpa using logCard_le (Fin n))

lemma finFun (h : Fits T n m) {k : ℕ} (g : Fits T (logCard J) k)
    (hT : 4 ≤ T) : Fits T (logCard (Fin n → J)) (max 1 (m+k) + 1) :=
  ((tiny hT (by norm_num : (0:ℝ)≤3) (by norm_num)).add (h.mul g)).lower
    (logCard_nn _) (by simpa only [Fintype.card_fin] using logCard_fun (Fin n) J)

lemma optType (h : Fits T (logCard I) n) : Fits T (logCard (Option I)) (max n 1 + 1) :=
  (h.add (small h.base (by norm_num : (0:ℝ)≤2) h.base)).lower
    (logCard_nn _) (logCard_option I)

lemma boolean (h : 4 ≤ T) : Fits T (logCard Bool) 1 :=
  tiny h (logCard_nn _) ((logCard_le _).trans (by norm_num))

lemma unitType (h : 4 ≤ T) : Fits T (logCard Unit) 1 :=
  tiny h (logCard_nn _) ((logCard_le _).trans (by norm_num))

end Fits

end LogRank.ScaleTransfer.Coord
