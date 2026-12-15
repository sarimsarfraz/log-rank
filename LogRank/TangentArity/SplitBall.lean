module
public import LogRank.TangentArity.Form
public import LogRank.ScaleModel.Observation

/-! Orthogonal decomposition of the complex unit ball for a real projection. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {I : Type} [Fintype I] [DecidableEq I] {P R : Mat I}

def InSpace (P : Mat I) (y : I → ℂ) := cnorm y ≤ 1 ∧ opC P y = y

omit [DecidableEq I] in
lemma radial_in (hp : P*P = P) (x : I → ℂ) :
    ∃ y, InSpace P y ∧ (cnorm (opC P x):ℂ) • y = opC P x := by
  let v := opC P x
  let y := (cnorm v : ℂ)⁻¹ • v
  have hv : opC P v = v := by unfold v; rw [← opC_mul,hp]
  have hy : opC P y = y := by unfold y; rw [opC_smul,hv]
  have hw := dual_le (star v)
  rw [unitDual,cnorm_star,star_star] at hw
  refine ⟨y,⟨hw,hy⟩,?_⟩
  change (cnorm v:ℂ) • ((cnorm v:ℂ)⁻¹ • v) = v
  rcases (cnorm_nn v).eq_or_lt with h|h
  · rw [cnorm_eq_zero.mp h.symm]
    simp
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne') v

lemma parts_perp (hs : Pᵀ = P) (hp : P*P = P) (x : I → ℂ) :
    opC P x ⬝ᵥ star (opC (1-P) x) = 0 := by
  rw [← opC_star,opC_dot,hs,← opC_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  simp [opC]

lemma parts_whole (P : Mat I) (x : I → ℂ) : opC P x + opC (1-P) x = x := by
  have he : (1-P).map Complex.ofReal = (1:Matrix I I ℂ) - P.map Complex.ofReal := by
    ext i j
    simp [Matrix.one_apply,apply_ite]
  rw [opC,opC,he,sub_mulVec,one_mulVec,add_sub_cancel]

theorem split_ball (hs : Pᵀ = P) (hp : P*P = P) {x : I → ℂ} (hx : cnorm x ≤ 1) :
    ∃ (a b : ℝ) (y z : I → ℂ), 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 ≤ 1 ∧
      InSpace P y ∧ InSpace (1-P) z ∧ x = (a:ℂ) • y + (b:ℂ) • z := by
  have hh : (1-P)*(1-P) = 1-P := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  obtain ⟨y,hy,he⟩ := radial_in hp x
  obtain ⟨z,hz,he'⟩ := radial_in hh x
  refine ⟨cnorm (opC P x),cnorm (opC (1-P) x),y,z,cnorm_nn _,cnorm_nn _,?_,hy,hz,?_⟩
  · have hm := cnorm_add_sq (opC P x) (opC (1-P) x)
    rw [parts_whole,parts_perp hs hp,Complex.zero_re,mul_zero,add_zero] at hm
    rw [← hm]
    exact pow_le_one₀ (cnorm_nn _) hx
  rw [he,he',parts_whole]



variable {U : Type} [Fintype U] {k q : ℝ}

lemma Room.cgrid (g : Room k q) (hu : (Fintype.card (RealSpace U):ℝ) ≤ q^25) :
    ∃ (J : Type) (_ : Fintype J) (w : J → U → ℂ),
      (Fintype.card J:ℝ) ≤ exp (q^100) ∧ (∀ j, cnorm (w j) ≤ 1) ∧
      ∀ v, cnorm v ≤ 1 → ∃ j, cnorm (v-w j) ≤ 1/q^16 := by
  obtain ⟨J,fJ,w,hJ,hw,he⟩ := g.grid hu (fun x => vnorm x ≤ 1) (fun _ h => h)
  refine ⟨J,fJ,fun j => decode U *ᵥ lift (w j),hJ,?_,?_⟩
  · intro j
    rw [← encode_norm,encode_decode]
    exact hw j
  intro v hv
  obtain ⟨j,hj⟩ := he (encode v) (by rwa [encode_norm])
  refine ⟨j,?_⟩
  rw [cnorm_sub_comm,← encode_norm,encode_sub,encode_decode]
  exact hj

omit [DecidableEq I] in
lemma Room.narrow (g : Room k q) {B : Matrix I U ℝ}
    (hu : (Fintype.card (RealSpace U):ℝ) ≤ q^25) (hb : Op B 1) (he : P = B*Bᵀ) :
    ∃ (J : Type) (_ : Fintype J) (w : J → I → ℂ),
      (Fintype.card J:ℝ) ≤ exp (q^100) ∧ (∀ j, cnorm (w j) ≤ 1) ∧
      ∀ v, InSpace P v → ∃ j, cnorm (v-w j) ≤ 1/q^16 := by
  obtain ⟨J,fJ,w,hJ,hw,hh⟩ := g.cgrid hu
  refine ⟨J,fJ,fun j => opC B (w j),hJ,?_,?_⟩
  · exact fun j => (small_c hb.small _).trans (hw j)
  intro v hv
  obtain ⟨j,hj⟩ := hh (opC Bᵀ v) ((small_c hb.transpose.small _).trans hv.1)
  refine ⟨j,?_⟩
  have h := (small_c hb.small _).trans hj
  rw [opC,mulVec_sub] at h
  change cnorm (opC B (opC Bᵀ v) - opC B (w j)) ≤ _ at h
  rwa [← opC_mul,← he,hv.2] at h

end LogRank.TangentArity.Cut
