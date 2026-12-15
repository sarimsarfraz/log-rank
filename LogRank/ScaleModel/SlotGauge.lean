module
public import LogRank.ScaleModel.PencilSlots

/-! A single gauge enforcing every partial bound on a product witness. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z] {p : ℕ}
  {A : Coeff p U H Z} {z : Word U p → ℂ} {v : Fin p → U → ℂ}
  {a K D R C P S M : ℝ} {L : ℕ}

def ProductWord (z : Word U p → ℂ) : Prop :=
  ∃ (c : ℝ) (v : Fin p → U → ℂ), 0 ≤ c ∧ z = (c:ℂ) • cword v

omit [Fintype U] in
lemma ProductWord.cword (v : Fin p → U → ℂ) : ProductWord (ScaleModel.cword v) :=
  ⟨1,v,zero_le_one,by simp⟩

omit [Fintype U] in
lemma ProductWord.scale (h : ProductWord z) (ha : 0 ≤ a) : ProductWord ((a:ℂ) • z) := by
  obtain ⟨c,v,hc,rfl⟩ := h
  exact ⟨a*c,v,mul_nonneg ha hc,by rw [smul_smul,Complex.ofReal_mul]⟩

lemma productWord_unit (h : ProductWord z) (hz : z ≠ 0) :
    ∃ v : Fin p → U → ℂ, (∀ i, cnorm (v i) = 1) ∧ z = (cnorm z:ℂ) • cword v := by
  obtain ⟨c,v,hc,rfl⟩ := h
  have hh : ∏ i, cnorm (v i) ≠ 0 := by
    rw [← cword_norm]
    intro he
    have hy : cword v = 0 := cnorm_eq_zero.mp he
    exact hz (by rw [hy,smul_zero])
  let u := fun i => (cnorm (v i) : ℂ)⁻¹ • v i
  refine ⟨u,fun i => ?_,?_⟩
  · unfold u
    rw [cnorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _)]
    exact inv_mul_cancel₀ (prod_ne_zero_iff.mp hh i (mem_univ _))
  · rw [cnorm_real_smul,abs_of_nonneg hc,cword_norm]
    have hu : cword u = ((∏ i, cnorm (v i) : ℝ):ℂ)⁻¹ • cword v := by
      funext w
      simp only [cword_apply, u, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_inv_distrib,
        Complex.ofReal_prod]
    rw [hu,smul_smul,Complex.ofReal_mul,mul_inv_cancel_right₀ (by exact_mod_cast hh)]

lemma accepted_of_slotBounds (hp : 1 ≤ p) (hP : 0 ≤ P) (hs : 0 ≤ S)
    (h : ProductWord z) (hz : cnorm z ≤ 1)
    (he : ∀ s : Finset (Fin p), COp (cslice (slotPencil A s) z) (P*S^s.card)) :
    Accepted A P S z := by
  by_cases hn : z = 0
  · refine ⟨0,0,⟨le_rfl,zero_le_one,fun i => by simp [cnorm_zero],fun s => ?_⟩,?_⟩
    · rw [zero_pow (by omega : p ≠ 0), Complex.ofReal_zero, zero_smul]
      exact (COp.zero _ _).mono (by positivity)
    · rw [zero_pow (by omega : p ≠ 0), Complex.ofReal_zero, zero_smul, hn]
  obtain ⟨v,hv,hh⟩ := productWord_unit h hn
  let t := (cnorm z)^((p:ℝ)⁻¹)
  have ht : t^p = cnorm z := rpow_inv_natCast_pow (cnorm_nn _) (by omega)
  refine ⟨t,v,⟨rpow_nonneg (cnorm_nn _) _,rpow_le_one (cnorm_nn _) hz (by positivity),
    fun i => (hv i).le,fun s => ?_⟩, by rw [ht,← hh]⟩
  rw [ht]
  exact slotPencil_recover (by rw [← hh]; exact he s) hv

structure TestsSlots (N : Gauge (Word U p)) (A : Coeff p U H Z) (P S M : ℝ) : Prop where
  actual : ∀ u, vnorm u ≤ 1 → Caps A u P S → N.adm (power p u)
  accepted : ∀ z, N.admC z → ProductWord z → Accepted A (M*P) S z

lemma slot_gauge (hcov : Cover C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (ha : 0 < a) (ha' : a ≤ 1) (hlarge : (2+D+1/a+log (2*R))^L ≤ log K)
    (hU : (Fintype.card (Word U p):ℝ) ≤ K^D)
    (hH : ∀ i, i ≤ p → (Fintype.card (Word U i):ℝ)*Fintype.card H ≤ K^D)
    (hZ : ∀ i, i ≤ p → (Fintype.card (Word U i):ℝ)*Fintype.card Z ≤ K^D)
    (hp : 1 ≤ p) (hP : 1 ≤ P) (hS : 1 ≤ S) (hA : Op (canonical A) R) :
    ∃ N : Gauge (Word U p), GaugeSize N R (2^p * exp (K^a)) ∧
      TestsSlots N A P S (multiplier C D a) := by
  have hf (s : Finset (Fin p)) :
      ∃ N : Gauge (Word U p), GaugeSize N R (exp (K^a)) ∧
        TestsPencil N (slotPencil A s) (P*S^s.card) (multiplier C D a) := by
    have hi : s.card ≤ p := by simpa using s.card_le_univ
    exact pencil_gauge hcov hK hD hR ha ha' hlarge hU
      (by simpa only [Fintype.card_prod,Nat.cast_mul] using hH _ hi)
      (by simpa only [Fintype.card_prod,Nat.cast_mul] using hZ _ hi)
      (slotPencil_bound hA _) (one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hS))
  choose N hn ht using hf
  refine ⟨gaugeFamily N,?_,⟨?_,?_⟩⟩
  · simpa only [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
      gaugeFamily_size hn
  · intro u hu hc
    have hu' : vnorm (power p u) ≤ 1 := by
      rw [power_norm]
      exact pow_le_one₀ (vnorm_nn _) hu
    exact gaugeFamily_adm hu' fun s => (ht s).actual _ hu' (hc.slotPencil hu s)
  · intro z hz hprod
    refine accepted_of_slotBounds hp (mul_nonneg (exp_pos _).le (zero_le_one.trans hP))
      (zero_le_one.trans hS) hprod hz.1 (fun s => ?_)
    rw [mul_assoc]
    exact (ht s).accepted _ (gaugeFamily_admC hz s)

end LogRank.ScaleModel
