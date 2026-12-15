module
public import LogRank.ScaleModel.Recenter

/-! Pairing the centered expansion against an orthogonal residual. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]
  {f y : I → X → Z → ℂ} {μ ν : Law X} {ε c K r B σ R N d t D δ M : ℝ} {m : ℕ}
  {z : X → V → ℝ} {a : Allowance} {L : Matrix V (RealSpace (I → Z)) ℝ}

lemma Allowance.Orthogonal.constant (h : a.Orthogonal μ z c ε) (hn : Shift μ ν c)
    (hd : 2 ≤ a.d) (hp : padFactor a.q ≤ a.P) (hs : 2 ≤ a.S)
    {v : V → ℝ} (hv : vnorm v ≤ N) (hN : 0 < N) :
    |ν.E (fun x => z x ⬝ᵥ v)| ≤ N*ε := by
  have hc := (Expressed.constant ν hv (le_refl 1) a.he 1).pad (le_refl 1) (Nat.zero_le a.q)
  refine h.test hn (hc.mono ?_ le_rfl ?_ (by norm_num) ?_) (fun x _ => hv) hN
  · linarith only [hd]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hp hN.le
  · rwa [one_mul]

lemma abs_sum_bound {J : Type} (s : Finset J) {f : J → ℝ} (h : ∀ j ∈ s, |f j| ≤ B) :
    |∑ j ∈ s, f j| ≤ s.card*B := by
  rw [← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ h)

lemma remainder_pair {u : I → Z → ℂ}
    (h₀ : |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (product u)))| ≤ N)
    (h₁ : ∀ i, |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (pin u i *ᵥ (f i x-y i x))))| ≤ N)
    (h₂ : ∀ s, 2 ≤ Finset.card s →
      |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (centeredPart u (fun i => f i x) s)))| ≤
        2^Fintype.card I * N) (hn : 0 ≤ N) :
    |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (remainder u (fun i => f i x) (fun i => y i x))))| ≤
      (1+2*(Fintype.card I:ℝ)+4^Fintype.card I)*N := by
  simp only [remainder_eq,encode_add,encode_sub,encode_sum,Matrix.mulVec_add,
    Matrix.mulVec_sub,Matrix.mulVec_sum,dotProduct_add,dotProduct_sub,dotProduct_sum,
    Law.E_add,Law.E_sub,Law.E_sum_finset]
  have hh : |∑ _i : I, ν.E (fun x => z x ⬝ᵥ L *ᵥ encode (product u))| ≤
      Fintype.card I*N := by
    simpa only [card_univ] using abs_sum_bound (univ : Finset I) (fun _ _ => h₀)
  have hs := abs_sum_bound (univ : Finset I) (fun i _ => h₁ i)
  simp only [card_univ,Matrix.mulVec_sub,encode_sub,dotProduct_sub,Law.E_sub] at hs
  have hm := abs_sum_bound (higher I) (fun s h => h₂ s (mem_filter.mp h).2)
  have hc : ((higher I).card : ℝ) ≤ 2^Fintype.card I := by
    exact_mod_cast (card_le_univ _).trans (Fintype.card_finset (α := I)).le
  have hb := hm.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← mul_assoc,← mul_pow,show (2:ℝ)*2=4 by norm_num] at hb
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₀ hh)) hs)) hb).trans ?_)
  exact le_of_eq (by ring)

theorem remainder_pair_bound
    (hplan : ManyPlan a m d t R N) (hd : 2 ≤ a.d) (hp : padFactor a.q ≤ a.P)
    (hI : Fintype.card I ≤ m) (htwo : TwoBound ν I (RealSpace Z) V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D) (hprod' : d⁻¹*d⁻¹ ≤ D)
    (hf : ∀ i, Recenter ν K r σ (scaled B (f i))) (hb : ∀ i, CBdd ν (f i) B)
    (hL : Op L M) (hB : 0 < B) (hR : (4*B)^Fintype.card I*(M*4^Fintype.card I) ≤ R)
    (ho : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1) (hN : 0 < N)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h₁ : ∀ i, |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode
      (pin (fun j => cmean ν (f j)) i *ᵥ (f i x-y i x))))| ≤ N*ε+δ) :
    |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (remainder (fun i => cmean ν (f i))
      (fun i => f i x) (fun i => y i x))))| ≤
      (1+2*(Fintype.card I:ℝ)+4^Fintype.card I)*(N*ε+δ) := by
  refine remainder_pair ?_ h₁ (fun _ h => centeredPart_bound hplan hI htwo hs hprod
    hprod' hf hL hB hR ho hn hz hN h) (by positivity)
  apply le_add_of_le_of_nonneg _ hδ
  apply ho.constant hn hd hp hplan.slope _ hN
  apply (hL.apply _).trans
  rw [encode_norm]
  refine (mul_le_mul_of_nonneg_left (cproduct_bound (fun i => (hb i).mean)) hL.nn).trans
    (le_trans ?_ (hR.trans hplan.hR))
  rw [mul_pow]
  have hm := hL.nn
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := Fintype.card I)
  calc
    _ = (1*B^Fintype.card I)*(M*1) := by ring
    _ ≤ _ := by gcongr

end LogRank.ScaleModel
