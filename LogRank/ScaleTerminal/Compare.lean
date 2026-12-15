module
public import LogRank.ScaleTerminal.Tensor

/-! The weighted comparison for individual linear images of products. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {X I J W U V : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype W]
  [Fintype U] [Fintype V] {G : Collection X} {P : G.Form W} {μ : Law X}
  {m : ℕ} {δ R B : ℝ}

lemma compare_scaled [DecidableEq I] [DecidableEq J]
    (h : G.Compare μ P m δ) (a : I → G.L) (b : J → G.L)
    (hab : G.budget a + G.budget b ≤ m) (hr : 0 < R)
    (A : Matrix (∀ j, G.U (b j)) (∀ i, G.U (a i)) ℝ) (ha : Op A R) :
    |actualTest μ A (fun i => G.u (a i)) (fun j => G.u (b j)) -
      formalTest A (fun i => P (a i)) (fun j => P (b j))| ≤ R*δ := by
  have ht := h a b hab _ ((ha.scale (inv_pos.mpr hr).le).mono (inv_mul_cancel₀ hr.ne').le).small
  simp only [actualTest,formalTest,smul_mulVec,dotProduct_smul,smul_eq_mul,Law.E_mul_left,
    Matrix.smul_apply,mul_assoc,← Finset.mul_sum,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hr)] at ht
  exact (inv_mul_le_iff₀ hr).mp ht

lemma Piece.compare (h : G.Compare μ P m δ)
    (p : Piece G U) (q : Piece G V) (hpq : p.size+q.size ≤ m)
    (A : Matrix V U ℝ) (hr : 0 < R) (ha : Op (q.Aᵀ * A * p.A) R) :
    |μ.E (fun x => q.eval x ⬝ᵥ A *ᵥ p.eval x) -
        pair A (p.poly P) (q.poly P)| ≤ R*δ := by
  rw [Piece.poly,Piece.poly,pair_right,pair_left]
  have ht := compare_scaled h p.a q.a hpq hr _ ha
  simp only [actualTest,formalTest,← mulVec_mulVec,mv_dot q.Aᵀ,transpose_transpose] at ht
  exact ht

lemma compare_products [DecidableEq I] [DecidableEq J]
    {U : I → Type} {V : J → Type} [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]
    (h : G.Compare μ P m δ) (hB : 1 ≤ B)
    (p : ∀ i, Piece G (U i)) (q : ∀ j, Piece G (V j))
    (hpq : (∑ i, (p i).size)+(∑ j, (q j).size) ≤ m)
    (hp : ∀ i, Op (p i).A B) (hq : ∀ j, Op (q j).A B)
    {A : Matrix (∀ j, V j) (∀ i, U i) ℝ} (ha : Small A) :
    |actualTest μ A (fun i => (p i).eval) (fun j => (q j).eval) -
        formalTest A (fun i => (p i).poly P) (fun j => (q j).poly P)| ≤
          B^(Fintype.card I + Fintype.card J)*δ := by
  have hb := zero_lt_one.trans_le hB
  have hc := ((Piece.op_tensor_const q hq).transpose.on_right (Op.of_small ha)).comp
    (Piece.op_tensor_const p hp)
  rw [mul_comm, ← pow_add] at hc
  have ht := Piece.compare h (Piece.tensor p) (Piece.tensor q)
    (by rwa [Piece.size_tensor,Piece.size_tensor]) A (by positivity) hc
  simp only [Piece.eval_tensor,Piece.poly_tensor] at ht
  exact ht

end LogRank.ScaleTerminal
