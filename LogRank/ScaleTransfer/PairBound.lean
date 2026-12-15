module

public import LogRank.ScaleTransfer.Slices

/-!
# A pair contraction of a symmetric state

Pair one distinguished position in turn with each other position. The
diagonal bound uses the squared Hilbert norm of T, and each off-diagonal
bound uses the square of its operator norm.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}

def insertPair (r : Fin (n+1)) (T : H × H → ℂ)
    (v : I → H → ℂ) (c : I → ℂ) : H × (Fin (n+1) → H) → ℂ :=
  fun a => placed r (row T a.1) v c a.2

def pairPart (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (θ : (Fin n → H) → ℂ) :=
  mix (fun i => c i * (pw n (v i) ⬝ᵥ θ)) (fun i => pair (v i) (v i))

lemma insert_same (r : Fin (n+1)) (T : H × H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :
    (insertPair r T v c ⬝ᵥ star (insertPair r T v c)).re =
      cnorm T^2 * cnorm (copies v c n)^2 := by
  rw [dot_rows, Complex.re_sum, cnorm_rows T, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  change (placed r (row T a) v c ⬝ᵥ star (placed r (row T a) v c)).re = _
  rw [placed_same,Complex.ofReal_re]

lemma insert_cross {r s : Fin (n+1)} (hrs : r ≠ s)
    {T : H × H → ℂ} {b : ℝ} (ht : BilBound T b) (hb : 0 ≤ b)
    (v : I → H → ℂ) (c : I → ℂ) :
    (insertPair r T v c ⬝ᵥ star (insertPair s T v c)).re ≤
      b^2 * cnorm (copies v c n)^2 := by
  have hn : n ≠ 0 := by
    intro h
    subst n
    omega
  have he := ht.conjugate.contract_power hb v c (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
  rw [dot_rows,Complex.re_sum]
  refine (sum_le_sum fun a _ => ?_).trans he
  change (placed r (row T a) v c ⬝ᵥ star (placed s (row T a) v c)).re ≤ _
  rw [placed_distinct hrs, Complex.ofReal_re]
  exact le_rfl

lemma insert_eval (r : Fin (n+1)) (T : H × H → ℂ)
    (x : H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :
    pair x (pw (n+1) x) ⬝ᵥ insertPair r T v c =
    (pair x x ⬝ᵥ T) * (pw n x ⬝ᵥ copies v c n) := by
  rw [dot_rows, pair_act, dotProduct, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  change ((x a) • pw (n+1) x) ⬝ᵥ placed r (row T a) v c = _
  rw [smul_dotProduct, smul_eq_mul, placed_pw, ← mul_assoc]
  rfl

lemma insert_pairPart (r : Fin (n+1)) (T : H × H → ℂ)
    (v : I → H → ℂ) (c : I → ℂ) (u : J → H → ℂ) (d : J → ℂ) :
    mix c (fun i => pair (v i) (pw (n+1) (v i))) ⬝ᵥ insertPair r T u d =
      pairPart v c n (copies u d n) ⬝ᵥ T := by
  simp only [pairPart,mix_dot,insert_eval]
  exact sum_congr rfl fun _ _ => by ring

lemma gram_sum_bound {z : Fin (n+1) → H → ℂ} {A B : ℝ}
    (hd : ∀ r, (z r ⬝ᵥ star (z r)).re ≤ A) (hb : 0 ≤ B)
    (ho : ∀ r s, r ≠ s → (z r ⬝ᵥ star (z s)).re ≤ B) :
    cnorm (∑ i, z i)^2 ≤ (n+1:ℝ) * A + (n+1:ℝ)^2 * B := by
  have hu (r s : Fin (n+1)) : (z r ⬝ᵥ star (z s)).re ≤
      (if s = r then A - B else 0) + B := by
    split
    next hs => subst s; rw [sub_add_cancel]; exact hd _
    next hs => rw [zero_add]; exact ho _ _ (Ne.symm hs)
  rw [cnorm_eq, star_sum, sum_dotProduct]
  simp only [dotProduct_sum,Complex.re_sum]
  have ht := sum_le_sum (s := univ) fun r _ => sum_le_sum (s := univ) fun s _ => hu r s
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at ht
  exact ht.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem pair_bound {T : H × H → ℂ} {b : ℝ} (ht : BilBound T b) (hb : 0 ≤ b)
    {v : I → H → ℂ} {c : I → ℂ} {u : J → H → ℂ} {d : J → ℂ}
    (hv : cnorm (copies v c (n+2)) ≤ 1) (hu : cnorm (copies u d n) ≤ 1) :
    ‖pairPart v c n (copies u d n) ⬝ᵥ T‖^2 ≤ cnorm T^2 / (n+1:ℝ) + b^2 := by
  let z (r : Fin (n+1)) := insertPair r T u d
  have hu' : cnorm (copies u d n)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (cnorm_nn _) hu 2
  have hz : cnorm (∑ r, z r)^2 ≤ (n+1:ℝ)*cnorm T^2 + (n+1:ℝ)^2*b^2 :=
    gram_sum_bound
      (fun r => (insert_same r T u d).le.trans (mul_le_of_le_one_right (sq_nonneg _) hu'))
      (sq_nonneg _) (fun _ _ h => (insert_cross h ht hb u d).trans
        (mul_le_of_le_one_right (sq_nonneg _) hu'))
  let x := mix c fun i => pair (v i) (pw (n+1) (v i))
  have hx : cnorm x ≤ 1 := (copies_succ v c (n+1)).symm.le.trans hv
  have hh : ‖x ⬝ᵥ ∑ r, z r‖ ≤ cnorm (∑ r, z r) :=
    (cs _ _).trans (mul_le_of_le_one_left (cnorm_nn _) hx)
  simp only [x,z,dotProduct_sum,insert_pairPart,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hh
  rw [Nat.cast_add,Nat.cast_one] at hh
  have hm := (pow_le_pow_left₀ (by positivity) hh 2).trans hz
  rw [mul_pow] at hm
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)< (n+1:ℝ)^2)
  refine hm.trans_eq ?_
  field_simp

end LogRank.ScaleTransfer.Coord
