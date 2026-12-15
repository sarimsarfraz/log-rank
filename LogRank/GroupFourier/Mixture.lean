module

public import LogRank.GroupFourier.Gram

/-! Constituent weights and kernels without choosing intertwining bases. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

variable {ι E : Type} [Fintype ι] [DecidableEq ι] (U : URep G ι)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : G → E)

def mixture (a : A) : ℝ :=
  (P.multiplicity U a : ℝ) * P.dim a / Fintype.card ι

lemma mixture_law [Nonempty ι] : IsLaw (P.mixture U) := by
  refine ⟨fun a => by unfold mixture; positivity, ?_⟩
  unfold mixture
  rw [← sum_div]
  have he : ∑ a, (P.multiplicity U a : ℝ) * P.dim a = Fintype.card ι := by
    have h := congrFun (P.decompose U) 1
    simp only [combine,URep.chi_one,Fintype.card_fin] at h
    exact_mod_cast h.symm
  rw [he,div_self (by positivity)]

lemma gram_of_rep
    (h : ∀ g t, ⟪V g,V t⟫_ℂ = U.chi (g * t⁻¹) / Fintype.card ι) :
    P.HasGram V (P.mixture U) := by
  intro g t
  rw [h,P.decompose U,combine,sum_div]
  refine sum_congr rfl fun a _ => ?_
  simp only [mixture,theta,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hd := P.dim_ne a
  rw [div_mul_div_comm,mul_right_comm, mul_div_mul_right _ _ hd]

lemma feat_eq_iff (a : A) (g t : G) :
    P.feat a g = P.feat a t ↔ (P.rep a).mat g = (P.rep a).mat t := by
  constructor
  · intro h
    ext i j
    have he := congrArg (fun v : P.Space a => v (j,i)) h
    simp only [feat_apply] at he
    exact (starRingEnd ℂ).injective
      ((div_left_inj₀ (Complex.ofReal_ne_zero.mpr (P.rootDim_pos a).ne')).mp he)
  intro h
  ext i
  rw [feat_apply,feat_apply,h]

variable {P V} {p : A → ℝ}

lemma HasGram.refines (h : P.HasGram V p)
    (a : A) (ha : p a ≠ 0) {g t : G} (he : V g = V t) :
    (P.rep a).mat g = (P.rep a).mat t := by
  rw [← P.feat_eq_iff]
  apply ext_inner_right ℂ
  intro v
  have hx := congrFun (h.readout_embed a v) g
  have hy := congrFun (h.readout_embed a v) t
  rw [readout,he] at hx
  have hc := hx.symm.trans hy
  simp only [Pi.smul_apply, smul_eq_mul] at hc
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha) hc

lemma HasGram.ker_le (h : P.HasGram V p) (hv : ∀ g, U.mat g = 1 → V g = V 1)
    {T : E} {a : A} (ha : a ∈ P.active (readout V T)) :
    U.ker ≤ (P.rep a).ker := by
  intro g hg
  rw [URep.mem_ker,← map_one (P.rep a).mat]
  apply h.refines _ _ (hv _ ((U.mem_ker g).mp hg))
  exact fun he => (P.mem_active _ _).mp ha (h.vanish a he T)

lemma HasGram.image_le (h : P.HasGram V p) (hv : ∀ g, U.mat g = 1 → V g = V 1)
    {T : E} {a : A} (ha : a ∈ P.active (readout V T)) :
    P.imageSize a ≤ U.ker.index := by
  rw [P.imageSize_eq]
  exact Nat.le_of_dvd Subgroup.index_pos (Subgroup.index_dvd_of_le (h.ker_le U hv ha))

end LogRank.GroupEntropy.Table
