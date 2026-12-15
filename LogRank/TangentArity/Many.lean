module
public import LogRank.TangentArity.Mixture

/-! Tensor comparison on just the selected slots, including a deterministic mark. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleCuts
variable {X A I V : Type} [Fintype X] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype V] {μ : Law X} {k D C ε t δ : ℝ} {u : Signal μ I} {S : Finset (Option A)}
  {L : ℕ}

lemma compare_energy {F : X → V → ℝ} {H R Δ : Mat V}
    (h : Dom (second μ F) (t • R + Δ)) (hh : Op H 1)
    (hd : Δ.PosSemidef) (ht : Δ.trace ≤ δ) :
    μ.E (fun x => vnorm (H *ᵥ F x)^2) ≤ t * (R * (Hᵀ*H)).trace + δ := by
  have hu := h.pair (gram_psd H)
  rw [trace_mul_comm,Matrix.add_mul,trace_add,Matrix.smul_mul,trace_smul,smul_eq_mul] at hu
  have he := hh.gram_dom.pair hd
  rw [trace_mul_comm,one_pow,one_smul,Matrix.one_mul] at he
  simp only [vnorm_sq,← quad_gram,trace_second]
  exact hu.trans (add_le_add le_rfl (he.trans ht))

structure ManyParams (I : Type) [Fintype I] (j : ℕ) (k D ε : ℝ) (L : ℕ) : Prop where
  base : 2 ≤ k
  size : 1 ≤ D
  pos : 0 < ε
  small : ε ≤ 1
  room : (2+D+j+1+log (2/ε))^L ≤ log k
  output : (Fintype.card I:ℝ)^j ≤ k^D

def coeff (C D : ℝ) (j : ℕ) := 2*(multiplier C D 1)^(2*j)

omit [Fintype A] in
lemma marked_many (g : ManyParams I S.card k D ε L)
    (hm : Multi C L) (hc : Scalar μ k 1 u.v) (i : I)
    {H : Mat (Words I S)} (h : Op H 1) :
    μ.E (fun x => vnorm (H *ᵥ product (entries u S i x))^2) ≤
      coeff C D S.card * (ScaleCuts.independent μ (entries u S i) * (Hᵀ*H)).trace +
        2*ε^2 := by
  have hx : (Fintype.card (Words I S):ℝ) ≤ k^D := by
    rw [word_card,Nat.cast_pow]
    exact g.output
  have room : (2+D+Fintype.card S+1/(1:ℝ)+log (2/ε))^L ≤ log k := by
    simpa only [Fintype.card_coe,div_one] using g.room
  have hq := hm (X:=X) (I:=↥S) (U:=fun _ => I) g.base g.size
    (by norm_num : (0:ℝ) < 1) le_rfl g.pos g.small room
  have eq : (fun i j : S => Classical.propDecidable (i=j)) = (inferInstance : DecidableEq S) :=
    Subsingleton.elim _ _
  rw [eq] at hq
  obtain ⟨Δ,hd,ht,hr⟩ := hq hx μ (entries u S i) (entries_unit u S i) (entries_scalar u S hc i)
  rw [Fintype.card_coe] at hr
  exact compare_energy (H:=H) hr h hd ht

omit [Fintype A] in
theorem many (g : ManyParams I S.card k D ε L)
    (hm : Multi C L) (hc : Scalar μ k 1 u.v) (hu : u.ensemble.Isotropic 2)
    {H : Mat (Words I S)} (h : Op H 1) :
    ∑ i, μ.E (fun x => vnorm (H *ᵥ product (entries u S i x))^2) ≤
      (Fintype.card I:ℝ) *
        (coeff C D S.card * (2/(Fintype.card I:ℝ))^S.card * hs2 H + 2*ε^2) := by
  refine (sum_le_sum (s:=univ) fun i _ => marked_many g hm hc i h).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,← trace_sum,← Matrix.sum_mul,
    sum_listed,Matrix.smul_mul,trace_smul,smul_eq_mul,sum_const,nsmul_eq_mul,
    card_univ,mul_add,mul_left_comm,mul_assoc (coeff _ _ _)]
  have ht := (mixed_dom u S hu).pair (gram_psd H)
  rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,← hs2_tr] at ht
  gcongr
  unfold coeff multiplier
  positivity

end LogRank.TangentArity.Cut
