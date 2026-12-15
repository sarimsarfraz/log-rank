module

public import LogRank.TangentAlgebra.Rotate
public import LogRank.ScaleAlgebra.Errors

/-!
# Perturbation from all crossing families across a fixed cut
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel
variable {I V Y : Type} [Fintype V]

/-- A doubled matrix paired on its input slots against a fixed test. -/
def liftPair (G : Matrix I V ℝ) (T : Matrix Y (V × V) ℝ) :=
  (G ⊗ₖ G) * Tᵀ

lemma liftPair_mul [Fintype I] (P : Mat I) (G : Matrix I V ℝ) (T : Matrix Y (V × V) ℝ) :
    liftPair (P*G) T = (P ⊗ₖ P) * liftPair G T := by
  rw [liftPair,liftPair,mul_kronecker_mul,Matrix.mul_assoc]

lemma liftPair_scale (s : ℝ) (G : Matrix I V ℝ) (T : Matrix Y (V × V) ℝ) :
    liftPair (s • G) T = s^2 • liftPair G T := by
  rw [liftPair,liftPair,smul_kronecker,kronecker_smul,smul_smul,sq,Matrix.smul_mul]

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]
  {n a : ℕ} {M : ℝ} {Z : Mat (A → W)} {D : Family A W}
  {S : Finset A} {p q : Blocks A} {G : Matrix (A → W) V ℝ}

lemma side_psd (n : ℕ) (d : Admissible D) (hp : p ∈ crossings S) :
    (sideTerm n D S p).PosSemidef :=
  pull_psd _ (kron_psd (term_pd n d (mem_parts.mpr ⟨(mem_crossings.mp hp).1,rfl⟩)).posSemidef
    ((Division.outside _ _).combine_psd (assemble_pd _ d _).posSemidef
      (assemble_pd _ d _).posSemidef))

lemma side_dom (n : ℕ) (d : Admissible D) (hp : p ∈ crossings S) :
    Dom (sideTerm n D S p) (whole n D) := by
  intro v
  rw [whole_expansion n D S,quad_sum]
  exact single_le_sum (f := fun q => quad (sideTerm n D S q) v)
    (fun q hq => quad_nonneg (side_psd _ d hq) _) hp

lemma free_psd (n : ℕ) (d : Admissible D) (S : Finset A) :
    (uncrossed n D S).PosSemidef :=
  pull_psd _ (kron_psd (assemble_pd _ d _).posSemidef (assemble_pd _ d _).posSemidef)

omit [Fintype W] in
lemma free_invariant (n : ℕ) (D : Family A W) (S : Finset A) :
    swapped S (uncrossed n D S) = uncrossed n D S ⊗ₖ uncrossed n D S := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  simp only [swapped,uncrossed,pull_apply,kron_entry,exchange_cut_left,exchange_cut_right]
  ring

variable [Fintype Y]

def pairFee (G : Matrix (A → W) V ℝ) (T : Matrix Y (V × V) ℝ)
    (S : Finset A) (P Q : Mat (A → W)) :=
  ip ((P ⊗ₖ Q) * liftPair G T) (rotate (shuffle W (exchange S)) (liftPair G T))

lemma pairFee_free [DecidableEq W] (G : Matrix (A → W) V ℝ)
    (T : Matrix Y (V × V) ℝ) (S : Finset A) (n : ℕ) (d : Admissible D) :
    pairFee G T S (uncrossed n D S) (uncrossed n D S) =
      let B := liftPair (root (free_psd n d S) * G) T
      ip B (rotate (shuffle W (exchange S)) B) := by
  have hp := free_psd n d S
  dsimp only
  rw [pairFee,rotate_commute _ (kron_psd hp hp) (free_invariant n D S),tensor_root,
    liftPair_mul]

lemma pairFee_sum (G : Matrix (A → W) V ℝ) (T : Matrix Y (V × V) ℝ)
    (S : Finset A) (n : ℕ) (D : Family A W) :
    pairFee G T S (whole n D) (whole n D) -
        pairFee G T S (uncrossed n D S) (uncrossed n D S) =
      ∑ z ∈ errors S S, pairFee G T S (sideTerm n D S z.1) (sideTerm n D S z.2) := by
  rw [whole_expansion n D S,errors,sum_erase_eq_sub
    (mem_product.mpr ⟨empty_crossings S,empty_crossings S⟩),sideTerm_empty,Finset.sum_product]
  simp only [pairFee,kron_sum_left,kron_sum_right,Matrix.sum_mul,ip_sum_left]
  rw [sum_comm]

variable [DecidableEq W] {T : Matrix Y (V × V) ℝ}

lemma Certificate.pairFee (h : Certificate (TangentAlgebra.scale a M) D G)
    (hM : 1 ≤ M) (ht : Op T (√M))
    (hp : p ∈ crossings S) (hq : q ∈ crossings S) (hne : (p,q) ≠ (∅,∅)) :
    |TangentAlgebra.pairFee G T S (sideTerm (TangentAlgebra.scale a M) D S p)
      (sideTerm (TangentAlgebra.scale a M) D S q)| ≤ crossingFee a M p q := by
  let n := TangentAlgebra.scale a M
  let P := sideTerm n D S p
  let Q := sideTerm n D S q
  have hd := h.profile.adm
  have hg := cogram_psd G
  have hx : ip (P ⊗ₖ Q) ((G ⊗ₖ G) * (G ⊗ₖ G)ᵀ) ≤ 1 := by
    rw [kron_trans,← mul_kronecker_mul,ip_comm,ip_kronecker]
    exact (mul_le_of_le_one_left (ip_nonneg hg (side_psd n hd hq))
      ((ip_dom hg (side_dom n hd hp)).trans_eq h.normal)).trans
      ((ip_dom hg (side_dom n hd hq)).trans_eq h.normal)
  have hu := penalty_pos n
  have hf := pf_pos p
  have hk := pf_pos q
  have hb := base_two a M
  have he := (crossed_trace h.profile hg h.normal h.control hp hq).trans
    (ratio_bound a M hp hq hne)
  rw [TangentAlgebra.pairFee,liftPair,← Matrix.mul_assoc]
  refine rotate_bound _ (kron_psd (side_psd _ hd hp) (side_psd _ hd hq)) _
    (zero_le_one.trans hM) ht hx ?_ ?_
  · unfold n at hu
    positivity
  rw [kron_trans,← mul_kronecker_mul]
  exact he

theorem Certificate.cut_loss (h : Certificate (TangentAlgebra.scale a M) D G)
    (ha : Fintype.card A = a) (hM : 1 ≤ M) (ht : Op T (√M)) (S : Finset A) :
    let n := TangentAlgebra.scale a M
    let B := liftPair (root (free_psd n h.profile.adm S) * G) T
    ip B (rotate (shuffle W (exchange S)) B) ≤
      ip (liftPair (whole n D * G) T) (rotate (shuffle W (exchange S)) (liftPair G T)) +
        4 / base a M ^ 8 := by
  let n := TangentAlgebra.scale a M
  have he := pairFee_sum G T S n D
  have hu := (abs_sum_le_sum_abs _ _).trans
    (le_trans (sum_le_sum (s := errors S S) (f := fun z =>
      |TangentAlgebra.pairFee G T S (sideTerm n D S z.1) (sideTerm n D S z.2)|)
      fun z hz => by
        obtain ⟨hn,hz⟩ := mem_erase.mp hz
        exact h.pairFee hM ht (mem_product.mp hz).1 (mem_product.mp hz).2 hn)
      (crossing_fee_sum ha hM S))
  rw [← he,pairFee_free G T S n h.profile.adm] at hu
  dsimp only
  rw [liftPair_mul (whole _ _)]
  exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact (neg_le_abs _).trans hu)

end LogRank.TangentAlgebra

