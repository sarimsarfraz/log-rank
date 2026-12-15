module

public import LogRank.ScaleTransfer.PolarPair

/-!
# Separately constrained powers

The same first-crossing estimate is applied a second time with just
two tensor factors. This avoids any dimension-dependent bound in the
division argument, including on the ordinary Hilbert part.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G X U : Type} [Fintype H] [Fintype G] [Fintype X] [Fintype U]
  {D : Set (H → ℂ)} {E : Set (G → ℂ)} {L k t : ℕ}
  {v : X → H → ℂ} {w : X → G → ℂ} {c p : X → ℂ} {M ε C : ℝ}
  {z : H × G → ℂ} {A : X → U → ℂ}

def PairTest (D : Set (H → ℂ)) (E : Set (G → ℂ)) (z : H × G → ℂ) :=
  ∀ u v, UnitTests D u → UnitTests E v → ‖pair u v ⬝ᵥ z‖ ≤ 1/16

lemma pair_contra {x : H × G → ℂ}
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) (hM : ∀ d ∈ D, cnorm d ≤ M)
    (hphase : HasPhases D) (hDE : ∀ d ∈ pairSet D E, cnorm d ≤ M-1)
    (hz : cnorm z ≤ M-1) (htest : PairTest D E z)
    (hlo : 1/2 ≤ (x ⬝ᵥ z).re)
    (hhi : ∀ d ∈ pairSet D E, (x ⬝ᵥ d).re ≤ 2)
    {u : H → ℂ} {y : G → ℂ} (he : M * cnorm (x-pair u y) ≤ 1/8) : False := by
  have hclose : ∀ d : H × G → ℂ, cnorm d ≤ M-1 →
      ‖x ⬝ᵥ d - pair u y ⬝ᵥ d‖ ≤ 1/8 := by
    intro d hd
    rw [← sub_dotProduct]
    refine (cs _ _).trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hd]) (cnorm_nn _)).trans he
  have h : ∀ d ∈ D, ∀ e ∈ E, ‖u ⬝ᵥ d‖ * ‖y ⬝ᵥ e‖ ≤ 3 := by
    intro d hd e he'
    have hp : pair d e ∈ pairSet D E := ⟨d,hd,e,he',rfl⟩
    rw [← norm_mul,← dot_pair]
    have h1 := phase_bound (pairSet_phases hphase) hhi _ hp
    have h2 := hclose _ (hDE _ hp)
    have h3 := norm_sub_le (x ⬝ᵥ pair d e) (x ⬝ᵥ pair d e - pair u y ⬝ᵥ pair d e)
    rw [sub_sub_cancel] at h3
    linarith only [h1,h2,h3]
  obtain ⟨u',y',hu',hy',heq⟩ := distribute_tests hD hM h
  have ht := htest _ _ hu' hy'
  have ht' : ‖pair u y ⬝ᵥ z‖ ≤ 3/16 := by
    rw [heq,smul_dotProduct,smul_eq_mul,norm_mul,Complex.norm_ofNat]
    linarith only [ht]
  have hc := (Complex.re_le_norm _).trans (hclose _ hz)
  rw [Complex.sub_re] at hc
  linarith only [hlo,ht',hc,Complex.re_le_norm (pair u y ⬝ᵥ z)]

structure PairSize (M C : ℝ) (L k : ℕ) : Prop where
  radius : 2 ≤ M
  cost : 0 ≤ C
  sample : 0 < (L:ℝ)
  sample_bound : 128*M^2 ≤ L
  absorb : C*3^k ≤ 4^k
  fit : ∃ (t : ℕ) (ε : ℝ), M^(t+2) ≤ 2^k ∧ 0 < ε ∧ 64*M^2*ε ≤ 1 ∧
    64*(1+M)^2 ≤ ε^2 * (t+1:ℝ)

theorem pair_power_unit (h : PairSize M C L k)
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) (hM : ∀ d ∈ D, cnorm d ≤ M)
    (hphase : HasPhases D) (hDE : ∀ d ∈ pairSet D E, cnorm d ≤ M-1)
    (hz : cnorm z ≤ M-1) (htest : PairTest D E z)
    (hbase : Reads A (fun i => pw k (pair (v i) (w i))) p 1)
    (hm : Moment A (fun i => pair (v i) (w i)) p (pairSet D E) L k C)
    (hn : cnorm (mix c A) ≤ 1) :
    ‖copies (fun i => pair (v i) (w i)) (fun i => c i * p i) k ⬝ᵥ pw k z‖ ≤ 16^k := by
  have hraw := hm.raw h.sample h.cost h.absorb hn
  have hb := hbase.bound zero_le_one c
  rw [one_mul] at hb
  have hcl := closure_bound hDE
  have hcomp : IsCompact (closure (pairSet D E)) :=
    (compact_cball _ (by linarith only [h.radius] : 0 ≤ M-1)).of_isClosed_subset
      isClosed_closure (fun _ hd => hcl _ hd)
  obtain ⟨t,ε,ht,he,hs,hε⟩ := h.fit
  by_contra! htop
  obtain ⟨x,_,hlo,hhi,d,hd⟩ := first_crossing h.radius ht he.le hε h.sample h.sample_bound
    hcomp hcl hz (hb.trans hn) hraw.closed htop
  have hxlo : 1/2 ≤ cnorm x * M :=
    hlo.trans ((Complex.re_le_norm _).trans ((cs _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hz]) (cnorm_nn _))))
  have hδ : 2*ε < cnorm x * (8*M*ε) := by
    linarith only [mul_le_mul_of_nonneg_right hxlo he.le,he]
  obtain ⟨u,y,huy⟩ := pair_approx hd hδ
  refine pair_contra hD hM hphase hDE hz htest hlo
    (fun _ hd => hhi _ (subset_closure hd)) (u := u) (y := y) ?_
  linarith only [mul_le_mul_of_nonneg_left huy (by linarith only [h.radius] : 0 ≤ M),hs]


lemma homogeneous_mix {F : (X → ℂ) → ℂ} (hC : 0 < C)
    (hf : ∀ (a : ℂ) c, F (fun i => a*c i) = a*F c)
    (h : ∀ c, cnorm (mix c A) ≤ 1 → ‖F c‖ ≤ C) (c : X → ℂ) :
    ‖F c‖ ≤ C * cnorm (mix c A) := by
  by_contra! hgt
  rw [mul_comm] at hgt
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between ((lt_div_iff₀ hC).mpr hgt)
  have hp := (cnorm_nn _).trans_lt hρ
  have hsmall : cnorm (mix (fun i => (ρ:ℂ)⁻¹*c i) A) ≤ 1 := by
    rw [← smul_mix,cnorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,inv_mul_le_iff₀ hp,mul_one]
    exact hρ.le
  have hb := h _ hsmall
  rw [hf,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    inv_mul_le_iff₀ hp] at hb
  exact (lt_div_iff₀ hC).mp hρ' |>.not_ge hb

theorem pair_power (h : PairSize M C L k)
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) (hM : ∀ d ∈ D, cnorm d ≤ M)
    (hphase : HasPhases D) (hDE : ∀ d ∈ pairSet D E, cnorm d ≤ M-1)
    (hz : cnorm z ≤ M-1) (htest : PairTest D E z)
    (hbase : Reads A (fun i => pw k (pair (v i) (w i))) p 1)
    (hm : Moment A (fun i => pair (v i) (w i)) p (pairSet D E) L k C)
    (c : X → ℂ) :
    ‖∑ i, c i * p i * (pair (v i) (w i) ⬝ᵥ z)^k‖ ≤ 16^k * cnorm (mix c A) := by
  refine homogeneous_mix (F := fun d => ∑ i, d i * p i * (pair (v i) (w i) ⬝ᵥ z)^k)
    (by positivity) ?_ ?_ c
  · intro a d
    simp only [mul_sum,mul_assoc]
  intro d hd
  simpa only [copies,mix_dot,dot_pw] using pair_power_unit h hD hM hphase hDE hz htest
    hbase hm hd

end LogRank.ScaleTransfer.Coord
