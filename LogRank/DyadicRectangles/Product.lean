module
public import LogRank.DyadicRectangles.Hidden
public import LogRank.DyadicNoise.Pointwise

/-!
# A pointwise obstruction to two different pairings
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Rectangle
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {w p : Law G}
  {a b c d : G} {N T : ℕ} {L : ℝ}

lemma shifted_ratio (hb : ∀ x : G, x+x=0) (w : Law G) (a b z : G) :
    ratio w a b (z+(a+b)) = ratio w a b z := by
  have hu (x y : G) : x + y + y = x := by rw [add_assoc,hb,add_zero]
  unfold ratio
  rw [show z+(a+b)+a = z+b by rw [add_comm a b,← add_assoc,hu],
    show z+(a+b)+b = z+a by rw [← add_assoc,hu],
    hu z b,
    add_assoc z a b, mul_comm (w (z+b)),mul_comm (w (z+(a+b)))]

lemma shifted_decay (hb : ∀ x : G, x+x=0) (w : Law G) (a b : G) :
    (∑ z, w (z+(a+b)) * phi (log (ratio w a b z))) = decay w a b := by
  unfold decay E
  rw [← sum_right (a+b) (fun z => w z * phi (log (ratio w a b z)))]
  simp_rw [shifted_ratio hb]

lemma scalar (x y : ℝ) :
    |1 - x*y| ≤ 1/4 + 8*((x-1)^2+(y-1)^2) := by
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (x-y),sq_nonneg (4*(x-1)-1),sq_nonneg (4*(y-1)-1),
      sq_nonneg (x-1),sq_nonneg (y-1)]
  · nlinarith only [sq_nonneg (x+y-2),sq_nonneg (4*(x-1)+1),sq_nonneg (4*(y-1)+1),
      sq_nonneg (x-1),sq_nonneg (y-1)]

/-- The product of four square roots is independent of the pairing. -/
def common (w : Law G) (a b c d z : G) :=
  exp ((log (w (z+a)) + log (w (z+b)) + log (w (z+c)) + log (w (z+d)))/2 - log (w z))

lemma common_eq (hw : ∀ z, 0 < w z) (he : a+b=c+d) (z : G) :
    common w a b c d z = w (z+(a+b)) *
      (exp (log (ratio w a b z)/2) * exp (log (ratio w c d z)/2)) := by
  rw [← exp_add,← exp_log (hw (z+(a+b))),← exp_add, log_ratio hw,log_ratio hw,
    add_assoc z a b,add_assoc z c d,he]
  unfold common
  congr 1
  ring

lemma common_bound (hb : ∀ x : G, x+x=0) (hw : ∀ z, 0 < w z) (he : a+b=c+d) :
    (∑ z, |w (z+(a+b)) - common w a b c d z|) ≤
      1/4 + 8*(decay w a b + decay w c d) := by
  calc
    _ ≤ ∑ z, (w (z+(a+b)) * (1/4) + 8 *
        (w (z+(a+b)) * phi (log (ratio w a b z)) +
          w (z+(c+d)) * phi (log (ratio w c d z)))) := by
      refine sum_le_sum fun z _ => ?_
      rw [common_eq hw he]
      let x := log (ratio w a b z)
      let y := log (ratio w c d z)
      have hm := (scalar (exp (x/2)) (exp (y/2))).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (phi_square x) (phi_square y)) (by norm_num)))
      rw [← he]
      change |w _ - w _ * (exp (x/2) * exp (y/2))| ≤ _
      rw [← mul_one_sub,abs_mul,abs_of_pos (hw _)]
      exact (mul_le_mul_of_nonneg_left hm (w.nn _)).trans_eq (by unfold x y; ring)
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,sum_add_distrib,
        shifted_decay hb,shifted_decay hb,sum_right _ w,w.total,one_mul]

lemma decay_obstruction (hb : ∀ x : G, x+x=0) (hw : ∀ z, 0 < w z)
    (he : a+b=c+d)
    (hs : 1 ≤ ∑ z, |w (z+(a+b)) - w (z+(a+d))|) :
    1 ≤ 16 * (decay w a b + decay w c d + decay w a d + decay w c b) := by
  have he' : a+d = c+b := by
    calc
      a+d = a+b+b+d := by rw [add_assoc a b b,hb,add_zero]
      _ = c+b := by rw [he,add_right_comm _ b d, add_assoc c d d,hb,add_zero]
  have hc : common w a b c d = common w a d c b := by
    ext z
    unfold common
    congr 1
    ring
  have h := common_bound hb hw he
  have h' := common_bound hb hw he'
  rw [hc] at h
  have ht := sum_le_sum (s := univ) fun z _ => abs_sub_le
    (w (z+(a+b))) (common w a d c b z) (w (z+(a+d)))
  simp_rw [abs_sub_comm (common w a d c b _) (w _),sum_add_distrib] at ht
  linarith only [h,h',ht,hs]

/-- A nontrivial rectangle necessarily dissipates at least a constant on one of
the four edges in the two displayed pairings. -/
theorem diss_obstruction (hr : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < w x) (hL : 2 ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (he : a+b=c+d) (hne : a ≠ c) :
    1 ≤ 16 * (diss w N a b + diss w N c d + diss w N a d + diss w N c b) := by
  have hne' : a+b ≠ a+d := by
    intro h
    exact hne (add_right_cancel (h.symm.trans he))
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  unfold diss
  rw [← add_div,← add_div,← add_div,← mul_div_assoc,le_div_iff₀ hp,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,mul_sum,
    show 1 * (N:ℝ) = ∑ _ ∈ range N, (1:ℝ) by simp]
  refine sum_le_sum fun i hi => ?_
  have hx := decay_obstruction hb (dyadic_pos hw i) he
    (scale_separated hr hb hw hL ht hne' (mem_range.mp hi))
  rw [← mul_add,← mul_add,← mul_add,mul_left_comm]
  exact hx.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))

end LogRank.Dyadic.Rectangle
