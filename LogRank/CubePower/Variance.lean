module
public import LogRank.CubePower.Site
public import LogRank.CubePower.EffectNorm

/-! Single-site response and orthogonality of distinct errors. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]

lemma insertAt_dot (i : J) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) (z w : ι × κ → ℝ) :
    insertAt i v z ⬝ᵥ insertAt i v w = z ⬝ᵥ w := by
  rw [insertAt,insertAt]
  change (∑ t, (fun s => pairVec (copiesVec _ v) z s * pairVec (copiesVec _ v) w s)
    (separate i t)) = _
  refine ((separate (ι := ι) (κ := κ) i).sum_comp
    (fun s => pairVec (copiesVec _ v) z s * pairVec (copiesVec _ v) w s)).trans ?_
  rw [← dotProduct,pair_dot_full,copies_unit v hv,one_mul]

variable [DecidableEq ι]

omit [DecidableEq J] in
lemma append_adjoint (v : κ → ℝ) (z : ι × κ → ℝ) (t : ι) :
    (appendVec v)ᵀ.mulVec z t = (fun b => z (t,b)) ⬝ᵥ v := by
  simp [appendVec,mulVec,dotProduct,Fintype.sum_prod_type,mul_comm]

omit [DecidableEq J] in
lemma error_orth (Q : Mat (ι × κ)) (f : ι → ℝ) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) (t : ι) :
    (fun b => (Q *ᵥ pairVec f v - pairVec (fixRight Q v *ᵥ f) v) (t,b)) ⬝ᵥ v = 0 := by
  rw [← append_adjoint,mulVec_sub,Pi.sub_apply]
  conv_lhs =>
    rhs
    rw [append_adjoint]
    change ((fixRight Q v *ᵥ f) t • v) ⬝ᵥ v
    rw [smul_dotProduct,hv,smul_eq_mul,mul_one]
  rw [fixRight,← mulVec_mulVec,← mulVec_mulVec,appendVec_mul,sub_self]

variable [DecidableEq κ]

lemma one_site_eq (i : J) (Q : Mat (ι × κ)) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) :
    fixRight (site i Q) (copiesVec J v) = fixRight Q v := by
  have ha (f g : ι → ℝ) :
      (fixRight (site i Q) (copiesVec J v) *ᵥ f) ⬝ᵥ g = (fixRight Q v *ᵥ f) ⬝ᵥ g := by
    simp only [fixRight,← mulVec_mulVec,← mv_dot,appendVec_mul,site_action]
    rw [← insertAt_simple i v g,insertAt_dot i hv]
  apply Matrix.ext_of_mulVec_single
  intro t
  ext s
  simpa only [dotProduct_single,mul_one] using ha (Pi.single t 1) (Pi.single s 1)

def residual (i : J) (Q : Mat (ι × κ)) (f : ι → ℝ) (v : κ → ℝ) :=
  site i Q *ᵥ pairVec f (copiesVec J v) - pairVec (fixRight Q v *ᵥ f) (copiesVec J v)

lemma residual_orth {i j : J} (h : i ≠ j) (Q : Mat (ι × κ))
    (f : ι → ℝ) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) :
    residual i Q f v ⬝ᵥ residual j Q f v = 0 := by
  have he (k : J) : residual k Q f v =
      insertAt k v (Q *ᵥ pairVec f v - pairVec (fixRight Q v *ᵥ f) v) := by
    rw [residual,site_action,insertAt_sub,insertAt_simple]
  rw [he,he]
  exact insertAt_orth _ _ h _ _ _ (error_orth Q f hv)

lemma residual_norm (i : J) {Q : Mat (ι × κ)} (hq : Contractive Q)
    (f : ι → ℝ) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) :
    residual i Q f v ⬝ᵥ residual i Q f v ≤ f ⬝ᵥ f := by
  let u := copiesVec J v
  let p := pairVec f u
  let g := fixRight Q v *ᵥ f
  have hu : u ⬝ᵥ u = 1 := copies_unit v hv
  have he : (site i Q *ᵥ p) ⬝ᵥ pairVec g u = g ⬝ᵥ g := by
    rw [← appendVec_mul,mv_dot]
    have hm := one_site_eq i Q hv
    unfold p u
    rw [← appendVec_mul,mulVec_mulVec,mulVec_mulVec,← fixRight,hm]
  have h := effect_norm (site_effect i hq) p
  have hp : p ⬝ᵥ p = f ⬝ᵥ f := by rw [show p = pairVec f u from rfl,pair_dot,hu,mul_one]
  change (site i Q *ᵥ p - pairVec g u) ⬝ᵥ (site i Q *ᵥ p - pairVec g u) ≤ _
  rw [dot_sub_sq,he,pair_dot,hu,mul_one]
  linarith [dot_nn g]

end LogRank.CubePower
