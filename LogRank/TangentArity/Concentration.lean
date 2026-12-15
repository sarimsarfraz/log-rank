module
public import LogRank.TangentArity.Tail

/-! A sharp deviation inequality around an event of probability at least half. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq J]
  {ε τ : ℝ}

def Concentrated (p : Law Ω) (g : Ω → I → ℂ) (ε : ℝ) : Prop :=
  ∀ S : Ω → Prop, 1/2 ≤ p.prob S → ∃ t : Ω → ℝ, (∀ x, 0 ≤ t x) ∧
    (∀ x, ∃ y, S y ∧ cnorm (g x - g y) ≤ 4 + (1+ε)*√(t x)) ∧
    p.E (fun x => exp ((1-ε)*t x)) ≤ 1/ε

lemma closest (p : Law Ω) (g : Ω → I → ℂ) (S : Ω → Prop) (hs : 0 < p.prob S) :
    ∃ F, Distance (I := I) F ∧ (∀ x, S x → F (g x) = 0) ∧
      ∀ x, ∃ y, S y ∧ cnorm (g x - g y) = F (g x) := by
  obtain ⟨z,hz⟩ := (p.condition S).exists_pos
  let W := univ.filter S
  have hw : W.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,((p.condition_pos_iff S hs z).mp hz).2⟩⟩
  choose y hy h using fun x => W.exists_min_image (fun y => cnorm (x - g y)) hw
  refine ⟨fun x => cnorm (x - g (y x)),?_,?_,fun x =>
    ⟨y (g x),(mem_filter.mp (hy _)).2,rfl⟩⟩
  · intro x t
    refine sub_le_iff_le_add.mpr ((h x _ (hy t)).trans ?_)
    simpa only [sub_add_sub_cancel] using cnorm_add (x-t) (t - g (y t))
  · intro x hx
    have hh := h (g x) x (mem_filter.mpr ⟨mem_univ _,hx⟩)
    rw [sub_self,cnorm_zero] at hh
    exact le_antisymm hh (cnorm_nn _)

lemma Distance.neg {F : (I → ℂ) → ℝ} (h : Distance F) : Distance (fun x => - F x) := by
  intro x y
  rw [neg_sub_neg,← cnorm_neg,neg_sub]
  exact h y x

theorem concentrated (s : Site Ω) (A : J → I → ℂ)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A 0 0)
    (hn : Fintype.card J * fee ε τ ≤ 1) :
    Concentrated (s.u.samples J) (fun x => move A (s.v ∘ x)) ε := by
  let p := s.u.samples J
  let g (x : J → Ω) := move A (s.v ∘ x)
  intro S hs
  have hp := full_samples s.u s.full (I := J)
  have hu : 0 < p.prob S := lt_of_lt_of_le (by norm_num) hs
  obtain ⟨F,hf,hz,hf'⟩ := closest p g S hu
  let f (x : J → Ω) := F (g x)
  have hh : p.E f ≤ 3 := by
    have hw := event_shift s A _ hf.neg he hA hd hn S hu (R := 0) (fun x hx => by
      change 0 ≤ -F (g x)
      rw [hz x hx,neg_zero])
    rw [E_neg,zero_sub,neg_neg] at hw
    have hs' : √(-log (p.prob S)) ≤ 1 := by
      apply sqrt_le_iff.mpr
      refine ⟨by norm_num,?_⟩
      rw [← log_inv]
      have hi := (one_div_le_one_div_of_le (by norm_num) hs)
      rw [one_div] at hi
      linarith only [hi,log_le_sub_one_of_pos (inv_pos.mpr hu)]
    refine hw.trans ?_
    exact (add_le_add (mul_le_mul (show 1+ε ≤ 2 by linarith) hs' (sqrt_nonneg _)
      (by norm_num)) le_rfl).trans (by norm_num)
  refine ⟨fun x => -log (tail p f x),tail_nn _ _,?_,tail_exp p f hp he he'⟩
  intro x
  obtain ⟨y,hy,hy'⟩ := hf' x
  refine ⟨y,hy,?_⟩
  have ht := event_shift s A F hf he hA hd hn (fun y => f x ≤ f y) (tail_pos p f hp x)
    (R := f x) (fun _ h => h)
  change cnorm (g x - g y) ≤ _
  rw [hy']
  change f x ≤ _
  change f x - p.E f ≤ (1+ε)*√(-log (tail p f x)) + 1 at ht
  linarith only [hh,ht]

end LogRank.TangentArity.Transport

