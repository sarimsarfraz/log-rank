module

public import LogRank.ScaleTransfer.GaugeRun

/-!
# Inverting a penalty on a real subspace

For a spanning matrix T of the chosen subspace use the map
T (BT)⁺. Its composition with B on the left is an orthogonal
projection. On the right, composition with B fixes the subspace.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type} [Fintype H] {B P : Mat H} {S : Submodule ℝ (H → ℝ)}

lemma columns_span (S : Submodule ℝ (H → ℝ)) :
    ∃ (I : Type) (_ : Fintype I) (T : Matrix H I ℝ), LinearMap.range T.mulVecLin = S := by
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian S
  let T : Matrix H t ℝ := Matrix.of fun i v => v.val i
  have he : Set.range T.col = (t : Set (H → ℝ)) := by
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    intro hv
    exact ⟨⟨v,hv⟩,rfl⟩
  exact ⟨t,inferInstance,T,by rw [range_mulVecLin,he,ht]⟩

structure Adapted (B : Mat H) (S : Submodule ℝ (H → ℝ)) (P : Mat H) : Prop where
  small : Small P
  cap : Small (B * P)
  range : ∀ u, P *ᵥ u ∈ S
  fix : ∀ u ∈ S, P *ᵥ (B *ᵥ u) = u

lemma adapted_exists [DecidableEq H] (S : Submodule ℝ (H → ℝ)) (hB : Dom 1 (Bᵀ * B)) :
    ∃ P, Adapted B S P := by
  obtain ⟨I,_,T,hT⟩ := columns_span S
  let P := T * back (B*T)
  have hBP : B * P = (B*T) * back (B*T) := (Matrix.mul_assoc _ _ _).symm
  have hcap : Small (B*P) := by rw [hBP]; exact range_small _
  refine ⟨P,?_,hcap,?_,?_⟩
  · intro v
    have h := hB (P *ᵥ v)
    rw [quad_one,quad_gram,mulVec_mulVec] at h
    exact h.trans (hcap _)
  · intro v
    rw [← hT]
    exact ⟨back (B*T) *ᵥ v,by rw [mulVecLin_apply,mulVec_mulVec]⟩
  intro u hu
  rw [← hT] at hu
  obtain ⟨w,rfl⟩ := hu
  rw [mulVecLin_apply]
  have h := hB (P *ᵥ (B *ᵥ (T *ᵥ w)) - T *ᵥ w)
  rw [quad_one,quad_gram,mulVec_sub,mulVec_mulVec _ B P,hBP,mulVec_mulVec _ B T,
    mulVec_mulVec _ (B*T*back (B*T)),back_right,sub_self,zero_dotProduct] at h
  rw [mulVec_mulVec _ B T]
  exact sub_eq_zero.mp (dot_eq_zero.mp (le_antisymm h (dot_nn _)))

lemma Adapted.fix_complex (h : Adapted B S P) {v : H → ℂ}
    (hr : (fun i => (v i).re) ∈ S) (hi : (fun i => (v i).im) ∈ S) :
    opC P (opC B v) = v := by
  have hre : (fun i => (opC P (opC B v) i).re) = (fun i => (v i).re) := by
    rw [opC,opC,mul_re,mul_re,h.fix _ hr]
  have him : (fun i => (opC P (opC B v) i).im) = (fun i => (v i).im) := by
    rw [opC,opC,mul_im,mul_im,h.fix _ hi]
  exact funext fun i => Complex.ext (congrFun hre i) (congrFun him i)

/-- The real part of a complex subspace. -/
def realSection (Q : Submodule ℂ (H → ℂ)) : Submodule ℝ (H → ℝ) where
  carrier := {v | lift v ∈ Q}
  zero_mem' := by
    change lift (0 : H → ℝ) ∈ Q
    rw [show lift (0 : H → ℝ) = 0 by funext i; simp [lift]]
    exact Q.zero_mem
  add_mem' := by
    intro u v hu hv
    change lift (u+v) ∈ Q
    rw [show lift (u+v) = lift u + lift v by funext i; simp [lift]]
    exact Q.add_mem hu hv
  smul_mem' := by
    intro a u hu
    change lift (a • u) ∈ Q
    rw [show lift (a • u) = (a:ℂ) • lift u by funext i; simp [lift]]
    exact Q.smul_mem _ hu

omit [Fintype H] in
lemma realSection.parts {Q : Submodule ℂ (H → ℂ)} {v : H → ℂ}
    (hv : v ∈ Q) (hs : star v ∈ Q) :
    (fun i => (v i).re) ∈ realSection Q ∧ (fun i => (v i).im) ∈ realSection Q := by
  constructor
  · have he : lift (fun i => (v i).re) = (1/2:ℂ) • (v + star v) := by
      funext i
      simp only [lift,Pi.smul_apply,Pi.add_apply,Pi.star_apply,smul_eq_mul,
        Complex.star_def,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    change lift _ ∈ Q
    rw [he]
    exact Q.smul_mem _ (Q.add_mem hv hs)
  have he : lift (fun i => (v i).im) = (-Complex.I/2) • (v - star v) := by
    funext i
    simp only [lift,Pi.smul_apply,Pi.sub_apply,Pi.star_apply,smul_eq_mul,
      Complex.star_def,Complex.sub_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [show -Complex.I / 2 * (2 * ((v i).im:ℂ) * Complex.I) =
        -Complex.I^2 * ((v i).im:ℂ) by ring,Complex.I_sq]
    ring
  change lift _ ∈ Q
  rw [he]
  exact Q.smul_mem _ (Q.sub_mem hv hs)

end LogRank.ScaleTransfer.Coord
