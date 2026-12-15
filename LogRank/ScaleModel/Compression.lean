module
public import LogRank.ScaleModel.Inflate

/-! A one-coefficient compression theorem with explicit finite costs. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer ScaleCuts

variable {p q m : ℕ} {K C D r s P S S' ε δ d z b : ℝ} {L J : ℕ}

def Compress (p q : ℕ) (d z P S S' ε c : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] {μ : Law X} {f : X → Z → ℝ} {e : ℝ},
    (Fintype.card Z:ℝ) ≤ z → Expressed μ p f d e P S →
      ∃ (ν : Law X) (g : X → Z → ℝ), Shift μ ν c ∧ Bdd ν (f-g) ε ∧
        Expressed ν q g (d+1) e (truncationFactor q*P) S'

lemma word_card_le {U : Type} [Fintype U] {i : ℕ} (hd : 1 ≤ d)
    (hU : (Fintype.card U:ℝ) ≤ d) (hi : i ≤ p) :
    (Fintype.card (Word U i):ℝ) ≤ d^p := by
  simp only [Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) hU i).trans (pow_le_pow_right₀ hd hi)

theorem compression (hreg : Regularization J) (hmul : Multi C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hr : 0 < r) (hrs : r < s) (hs : s ≤ 1)
    (hg : 192/r ≤ log K)
    (hl : (2+log 3+log (2*D)+1/(s-r))^J ≤ log K)
    (hlarge : (2+D+p+1/r+log (2/δ))^L ≤ log K)
    (hd : 1 ≤ d) (hd' : d+1 ≤ K^D) (hdp : d^p ≤ K^D)
    (hq : q ≤ p) (hm : m ≤ q) (hP : 1 ≤ P) (hS : 1 ≤ S) (hSS : S ≤ S')
    (hS' : ∀ j, q < j+m → S^q ≤ S'^j)
    (he : 0 < ε) (he' : (p+1:ℝ)*ε ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : (multiplier C D r)^2 * (4*K^(-r/6))^2 ≤ b) (hb' : b ≤ 1)
    (h1 : 2^p * (P*S^p*(p*(4*K^(-r/6)))) ≤ 1)
    (h2 : (p+1:ℝ)^2 * ((4*(2*b^m*z + 2*δ^2)*(8^p*(2*P*S^p))^2)/ε^2) ≤ 1/2) :
    Compress p q d z P S (4*S') ((p+1:ℝ)*ε) (K^s+log 2) := by
  intro X Z _ _ μ f e hZ hf
  obtain ⟨U,H,_,_,A,u,v,hU,hH,hu,hv,hA⟩ := hf
  obtain ⟨ρ,hρ,hc,ht⟩ := regularize_centered hreg hK hD hr hrs hs hg hl
    ((add_le_add_left hU _).trans hd') hu
  have hbase := power_dom_of_multi (m := m) hmul hK hD hr (hrs.le.trans hs) hδ hδ' hlarge
    (fun _ hi => (word_card_le hd hU hi).trans hdp) (hu.shift hρ) hc (sq_nonneg _) ht hb hb'
  have hb0 := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hb
  have h2' : (p+1:ℝ)^2 *
      ((4*(2*b^m*Fintype.card Z + 2*δ^2)*(8^p*(2*P*S^p))^2)/ε^2) ≤ 1/2 := by
    apply le_trans _ h2
    gcongr
  obtain ⟨ν,B,hν,hB⟩ := compress_dom (A := A) (hu.shift hρ)
    (fun x hx => (hA x (hρ.support hx)).1) ht (by positivity) hbase
    (by positivity) (by positivity) hq hm hP hS hSS hS' he he' h1 h2'
  have hshift := hρ.trans hν
  refine ⟨ν,fun x => atPower B (padVec (u x)) *ᵥ v x,hshift,?_,
    Option U,H,inferInstance,inferInstance,B,fun x => padVec (u x),v,?_,hH,
    fun x hx => padVec_unit (hu x (hshift.support hx)),hv.shift hshift,fun x hx =>
      ⟨(hB x hx).1,rfl⟩⟩
  · intro x hx
    have hh := (hB x hx).2.eval (hv x (hshift.support hx))
    rw [sub_mulVec, mul_one] at hh
    rw [Pi.sub_apply, (hA x (hshift.support hx)).2]
    exact hh
  · simpa using add_le_add_left hU 1

#print axioms compression

end LogRank.ScaleModel
