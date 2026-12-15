module
public import LogRank.Interaction.Hidden.Hellinger
public import LogRank.Heat.Asymmetric

/-!
# One filler suffices

Mix the laws of (sample, filler) and (filler, sample). The sum cannot
distinguish the two orders. The information lost by hiding their order is
at least the information lost in the first marginal, which controls the
original relative entropy by the Hellinger comparison. The contraction
has no additive error.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] {m : ℝ}

def half (p q : Law G) : Law G where
  mass x := (p x + q x) / 2
  nn x := div_nonneg (add_nonneg (p.nn _) (q.nn _)) (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, p.total, q.total]; norm_num

theorem E_half (p q : Law G) (f : G → ℝ) :
    (half p q).E f = (p.E f + q.E f) / 2 := by
  simp only [E, half, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib]

lemma half_left (p q : Law G) : p.AC (half p q) := fun x h =>
  div_pos (add_pos_of_pos_of_nonneg h (q.nn x)) (by norm_num)

lemma half_right (p q : Law G) : q.AC (half p q) := fun x h =>
  div_pos (add_pos_of_nonneg_of_pos (p.nn x) h) (by norm_num)

lemma half_AC {p q r : Law G} (hp : p.AC r) (hq : q.AC r) : (half p q).AC r := by
  intro x hx
  change 0 < (p x + q x) / 2 at hx
  rcases lt_or_ge 0 (p x) with h|h
  · exact hp x h
  exact hq x (by linarith)

lemma pair_AC {A : Type} [Fintype A] {p q : Law G} {r s : Law A}
    (h : p.AC q) (h' : r.AC s) : (p.pair r).AC (q.pair s) := by
  intro x hx
  exact mul_pos (h _ (pos_of_mul_pos_left hx (r.nn _))) (h' _ (pos_of_mul_pos_right hx (p.nn _)))

lemma KL_half (p q r : Law G) :
    2 * (half p q).KL r + (p.KL (half p q) + q.KL (half p q)) =
      p.KL r + q.KL r := by
  simp only [KL, E_half, E_sub]
  ring

variable [AddCommGroup G]

lemma half_push_add (p q : Law G) :
    (half (p.pair q) (q.pair p)).push (fun x => x.1 + x.2) = p ⊛ q := by
  apply ext_E
  intro f
  rw [E_push, E_half, ← E_push _ (fun x : G × G => x.1 + x.2) f,
    ← E_push (q.pair p) (fun x : G × G => x.1 + x.2) f, pair_sum, pair_sum, conv_comm q p]
  ring

/-- A strong data-processing inequality for convolution with one fresh
sample. The logarithm bound is needed only on positive reference atoms. -/
theorem contract {p q : Law G} (hm : 1 ≤ m)
    (hq : ∀ x, 0 < q x → -log (q x) ≤ m) (h : p.AC q) :
    36 * m * (p ⊛ q).KL (q ⊛ q) + p.KL q ≤ 36 * m * p.KL q := by
  let u := p.pair q
  let v := q.pair p
  let r := q.pair q
  let w := half u v
  have hw : w.AC r := half_AC (pair_AC h (AC.refl q)) (pair_AC (AC.refl q) h)
  have hs : (p ⊛ q).KL (q ⊛ q) ≤ w.KL r := by
    have hs := KL_push_le hw (fun x => x.1 + x.2)
    rwa [show w = half (p.pair q) (q.pair p) from rfl, half_push_add p q,
      show r = q.pair q from rfl, pair_sum q q] at hs
  have hu : u.AC w := half_left _ _
  have hv : v.AC w := half_right _ _
  have hu' := hu.push Prod.fst
  have hv' := hv.push Prod.fst
  have hu'' : p.KL (w.push Prod.fst) ≤ u.KL w := by
    simpa only [u, pair_fst] using KL_push_le hu Prod.fst
  have hv'' : q.KL (w.push Prod.fst) ≤ v.KL w := by
    simpa only [v, pair_fst] using KL_push_le hv Prod.fst
  rw [show u = p.pair q from rfl, pair_fst] at hu'
  rw [show v = q.pair p from rfl, pair_fst] at hv'
  have he := (KL_variance hm hq h hu' hv').trans
    (mul_le_mul_of_nonneg_left (add_le_add hu'' hv'') (by linarith))
  have hqq : q.KL q = 0 := by simp [KL]
  have hk : 2 * w.KL r + (u.KL w + v.KL w) = 2 * p.KL q := by
    refine (KL_half u v r).trans ?_
    rw [show u = p.pair q from rfl, show v = q.pair p from rfl, show r = q.pair q from rfl,
      KL_pair _ _ h (AC.refl q), KL_pair _ _ (AC.refl q) h, hqq]
    ring
  linarith only [he, congrArg (fun a : ℝ => 18 * m * a) hk,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 36 * m by linarith)]

end LogRank.Interaction.Hidden
