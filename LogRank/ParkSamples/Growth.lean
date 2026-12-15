module
public import LogRank.ParkSamples.Average

/-! The interaction ratio increases at a constant multiplicative cost in sparsity. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Family

variable (F : Family G)

variable {F} {d r : ℝ}

lemma ratio_arith {H E R Q : ℝ} (hd : 0 < d)
    (hh : 0 < H) (he : d * H ≤ E)
    (hq : Q ≤ 36*(R+Q-2*E) + d/73*E) :
    (d+d^2/73)*(2*H-E) ≤ R ∨ (d+d^2/73)*E ≤ Q := by
  by_contra! h
  have hj := h.1
  have hv := h.2
  have hx : 0 < E := (mul_pos hd hh).trans_le he
  have hJ : R + Q - 2*E < 2*d^2/73*H := by
    linarith only [hj,hv,he]
  have hm : d^2 * H ≤ d * E := by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left he hd.le
  linarith only [hJ,he,hj,hq,hm,mul_nonneg (sq_nonneg d) hx.le]

lemma post_bound (hb : ∀ x : G, x+x=0) (hm : ProjectionEstimate G)
    (hd : 0 < d) (hr : 0 ≤ r) (hsmall : 2^21*r ≤ d^2)
    (hs : F.Sparse (2*r)) :
    F.post.e ≤ 36*(F.sums.e + F.post.e - 2*F.e) + d/73 * F.e := by
  have h := charge hm (F.sparse_post hs) (by positivity) (div_pos hd (by norm_num : (0:ℝ) < 3072))
  have hx : 2*r/(d/3072) + 26*(d/3072) ≤ d/73 := by
    apply add_le_of_le_sub_right
    rw [div_le_iff₀ (by positivity)]
    linarith only [hsmall,sq_nonneg d]
  have hh := F.post_doubling hb
  rw [h_sums,h_post] at hh
  rw [h_post] at h
  linarith only [h,hh,mul_le_mul_of_nonneg_right hx F.e_nn]

theorem growth (hb : ∀ x : G, x+x=0) (hm : ProjectionEstimate G)
    (hd : 0 < d) (hr : 0 ≤ r) (hsmall : 2^21*r ≤ d^2)
    (hh : 0 < F.h) (he : d*F.h ≤ F.e) (hs : F.Sparse (2*r))
    (hv : F.sums.Sparse (4*r)) :
    ∃ P : Family G, 0 < P.h ∧ (d+d^2/73)*P.h ≤ P.e ∧ P.Sparse (4*r) := by
  have hq := post_bound hb hm hd hr hsmall hs
  rcases ratio_arith hd hh he hq with h|h
  · exact ⟨F.sums,by rw [h_sums]; linarith only [hh,F.e_le],by rwa [h_sums],hv⟩
  refine ⟨F.post,by rw [h_post]; exact (mul_pos hd hh).trans_le he,by rwa [h_post],fun V => ?_⟩
  exact (F.sparse_post hs V).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hr]) (size_nn V))

end Family

end LogRank.Park
