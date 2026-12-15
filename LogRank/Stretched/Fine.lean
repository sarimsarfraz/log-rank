module
public import LogRank.Stretched.Twist
public import LogRank.Heat.ShortSpec

/-!
# A shorter entropy budget on the event of a specified parent set

We need one guess per set for the coefficient lower bound. Choosing
the most likely label in each observed fiber avoids any bookkeeping
about ranks in a list, including ties.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem short_to_weak (hb : ShortBound η K d) : WeakBound η K d := by
  intro Ω I _ _ _ μ X Y E J j hc hn he hr hw
  have h : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
  have h' : ((max 1 J.card:ℕ):ℝ) ≤ Fintype.card I :=
    Nat.cast_le.mpr (max_le h (card_le_univ _))
  have hh := log_le_log (by positivity : 0 < 2 * ((max 1 J.card:ℕ):ℝ))
    (mul_le_mul_of_nonneg_left h' (by norm_num))
  have hhh := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1000 * d)
  obtain ⟨h₁,h₂⟩ := hb Ω I μ X Y E J j hc hn he hr hw
  exact ⟨h₁.trans hhh,h₂.trans hhh⟩

omit [DecidableEq I] in
theorem fine_scale (h : Scale d D (Fintype.card I) K L)
    (s : Finset I) (hs : s.card ≤ D) :
    1000 * (d:ℝ) * log (2 * (↑(max 1 s.card):ℝ)) ≤ (D:ℝ)^2/4/4 := by
  have hn : 1 ≤ D := Nat.one_le_cast.mp h.D1
  have hh : ((max 1 s.card:ℕ):ℝ) ≤ D := Nat.cast_le.mpr (max_le hn hs)
  have hl : log (2 * (↑(max 1 s.card):ℝ)) ≤ 2 * D := by
    apply (log_le_sub_one_of_pos (by positivity)).trans
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 1000*d)).trans ?_
  rw [h.dD]
  linarith only [sq_nonneg (d:ℝ)]

def exactSet (η : Law G) (K : ℝ) (d : ℕ) (j : I) (s : Finset I)
    (t : (I → G) × (I → G)) : Prop :=
  Rows.J η K t.1 (t.2 j) = s ∧ good η K d Prod.fst Prod.snd t

theorem single_lower (h : Scale d D (Fintype.card I) K L)
    (hb : ShortBound η K d) (σ : G → ℂ) (hu : ∀ a, ‖σ a‖ = 1)
    (j : I) (s : Finset I) (hs : s.card ≤ D) :
    3/4 * exp (-((D:ℝ)^2/4)) *
      ((Rows.draw η I).prob (exactSet η K d j s) - K ^ (-(1/100:ℝ))) ≤
      singleMass η K σ s := by
  let μ := Rows.draw η I
  let P := exactSet η K d j s
  by_cases hp : K ^ (-(1/100:ℝ)) ≤ μ.prob P
  · have hw (t : (I → G) × (I → G)) (ht : 0 < μ t) (ht' : P t) (i : I) (hi : i ∉ s) :
        weak μ Prod.fst (fun y => y.2 j) K i t := by
      rw [erase_weak (erase_law η I) K i j ht,ht'.1]
      exact hi
    have hh := (hb _ I μ Prod.fst Prod.snd P s j (Rows.coupling η I) h.size hp
      (fun _ _ hh => hh.2) hw).2.trans (fine_scale h s hs)
    have ht : 0 < (D:ℝ)^2/4 := by linarith only [h.D1,h.D2]
    have ht' : (D:ℝ)^2/4 ≤ log K / 10 := by
      linarith only [h.D1,h.D2,h.D3,h.hL,h.truncation]
    obtain ⟨g,hg⟩ := exists_guesser _ _ _ _ ht ht' hh
    let guess (x : I → G) := g (fun i : s => x i)
    refine le_trans ?_ (guess_le_single η K σ hu s j guess)
    rw [mul_comm]
    have hk := (rpow_pos_of_pos h.Kpos (-(1/100:ℝ))).le
    refine le_trans (mul_le_mul (sub_le_self _ hk) hg (by positivity) (μ.prob_nn _)) ?_
    rw [prob_cond_mul]
    exact μ.prob_mono fun _ ht => ⟨ht.1.1,ht.2⟩
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (not_le.mp hp).le)).trans (singleMass_nn _ _ _ _)

end LogRank.Stretched
