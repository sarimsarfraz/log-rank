module

public import LogRank.ScaleAlgebra.Pair

/-!
# A positive matrix comparison principle in the Frobenius norm
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J : Type} [Fintype I] [Fintype J]
variable {R : Mat (I × J)} {E X : Mat I} {F Y : Mat J} {c : ℝ}

lemma response_extreme (hr : R.PosSemidef) (hx : X ∈ coneBall I) (hy : Y.PosSemidef)
    (hm : ∀ U ∈ coneBall I, probe R U Y ≤ probe R X Y) :
    response R Y = probe R X Y • X := by
  rw [probe_response]
  apply cone_extreme (response_psd hr hy) hx
  intro U hu
  simpa only [probe_response] using hm U hu

/-- For a positive form, upper bounds on the images of one positive definite
pair suffice to control the full norm on the two positive cones. -/
lemma compare_ball (hr : R.PosSemidef) (hc : 0 ≤ c) (he : E.PosDef) (hf : F.PosDef)
    (hl : ∀ U : Mat I, U.PosSemidef → probe R U F ≤ c * ip U E)
    (hk : ∀ V : Mat J, V.PosSemidef → probe R E V ≤ c * ip V F)
    (hx : X ∈ coneBall I) (hy : Y ∈ coneBall J) : probe R X Y ≤ c := by
  obtain ⟨⟨U,V⟩,⟨hu,hv⟩,hm⟩ := (coneBall_compact.prod coneBall_compact).exists_isMaxOn
    (coneBall_nonempty.prod coneBall_nonempty) (probe_continuous R).continuousOn
  have hm' {A : Mat I} {B : Mat J} (ha : A ∈ coneBall I) (hb : B ∈ coneBall J) :
      probe R A B ≤ probe R U V := hm (a := (A,B)) ⟨ha,hb⟩
  refine (hm' hx hy).trans ?_
  have hu' : response R V = probe R U V • U :=
    response_extreme hr hu hv.1 (fun W hw => hm' hw hv)
  have hv' : response (turn R) U = probe R U V • V := by
    rw [probe_comm]
    apply response_extreme (turn_psd hr) hv hu.1
    intro W hw
    rw [← probe_comm,← probe_comm]
    exact hm' hu hw
  have hlu := hl U hu.1
  have hkv := hk V hv.1
  rw [probe_response_right,hv',ip_smul_right,ip_comm F V] at hlu
  rw [probe_response,hu',ip_smul_right,ip_comm E U] at hkv
  by_cases hz : U = 0
  · rw [probe_response,hz,ip_zero]
    exact hc
  have hp := add_pos_of_pos_of_nonneg (ip_pos hu.1 hz he) (ip_nonneg hv.1 hf.posSemidef)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_add,mul_add,add_comm (c * _)]
  exact add_le_add hkv hlu

open scoped ComplexOrder

lemma cone_normalize (hx : X.PosSemidef) (hx' : 0 < fnorm X) :
    (fnorm X)⁻¹ • X ∈ coneBall I := by
  refine ⟨hx.smul (by positivity),?_⟩
  rw [fnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hx'.ne']

theorem compare_probe (hr : R.PosSemidef) (hc : 0 ≤ c) (he : E.PosDef) (hf : F.PosDef)
    (hl : ∀ U : Mat I, U.PosSemidef → probe R U F ≤ c * ip U E)
    (hk : ∀ V : Mat J, V.PosSemidef → probe R E V ≤ c * ip V F)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    probe R X Y ≤ c * fnorm X * fnorm Y := by
  by_cases h : X = 0
  · rw [probe_response,h,ip_zero,fnorm_zero.mpr rfl,mul_zero,zero_mul]
  by_cases k : Y = 0
  · rw [probe_response_right,k,ip_zero,fnorm_zero.mpr rfl,mul_zero]
  have hx' := fnorm_pos.mpr h
  have hy' := fnorm_pos.mpr k
  have hm := compare_ball hr hc he hf hl hk (cone_normalize hx hx') (cone_normalize hy hy')
  rw [probe_smul,inv_mul_le_iff₀ hx',inv_mul_le_iff₀ hy'] at hm
  exact hm.trans_eq (by ring)

#print axioms compare_probe

end LogRank.ScaleAlgebra
