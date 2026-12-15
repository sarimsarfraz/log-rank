module

public import LogRank.SolvableSquare.Lower.Book

/-!
# Retaining mass on short lists of ready letters

The candidate calculation only requires the observed strong slots.
Intersect the successful event with the decoder and duplication
event, then use the exact conditional law to sum the coefficient
estimates over all small support sets.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open MonoidRows Entropy.Law
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {I : Type} [Fintype I] [DecidableEq I]
  {η : Law (Key P)} {K L : ℝ} {d D : ℕ}
  {u : Key P → G → ℂ} {dec : Key P → Key P → Key P}

open Stretched (Scale small sets mem_sets)
namespace Lower

def massMean (η : Law (Key P)) (K : ℝ) (D : ℕ) (u : Key P → G → ℂ)
    (dec : Key P → Key P → Key P) (I : Type) [Fintype I] [DecidableEq I] : ℝ :=
  (η.samples I).E fun X => (uniform G).E fun g => (uniform (Noise I G)).E fun ω =>
    ∑ s ∈ sets I D, ‖poly η K D u dec X g ω s‖

variable (book : Finset I → (I → Key P) → Finset (Key P)) (j : I)

theorem list_probability (hu : ∀ a, Coeff (charVal a) (u a))
    (hn : ∀ a, 0 < η a → size (u a) = 1)
    (hc : ∀ s X, ((book s X).card:ℝ) ≤ exp ((D:ℝ)^2/4)) (s : Finset I) :
    (1/2:ℝ)^D * (draw η I).prob (fun t => J η K t.1 (t.2 j) = s ∧
      hit book η K D u dec t.1 s (t.2 j)) ≤
      exp ((D:ℝ)^2/4) * (η.samples I).E (fun X => averageCoeff η K D u dec X s) := by
  rw [prob_E]
  have he := E_p η j (fun X a =>
    if J η K X a = s ∧ hit book η K D u dec X s a then 1 else 0)
  convert! (show (1/2:ℝ)^D * ((draw η I).E (fun t => if J η K t.1 (t.2 j) = s ∧
    hit book η K D u dec t.1 s (t.2 j) then 1 else 0)) ≤ _ from ?_) using 1
  · congr 1; apply congrArg; funext t; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [he,← E_mul_left,← E_mul_left]
  exact E_mono _ fun X _ => list_lower book hu hn hc X s

def retained (η : Law (Key P)) (K : ℝ) (D : ℕ) (u : Key P → G → ℂ) (dec : Key P → Key P → Key P)
    (t : (I → Key P) × (I → Key P)) : Prop :=
  J η K t.1 (t.2 j) ∈ sets I D ∧ hit book η K D u dec t.1 (J η K t.1 (t.2 j)) (t.2 j)

theorem retained_bound (hu : ∀ a, Coeff (charVal a) (u a))
    (hn : ∀ a, 0 < η a → size (u a) = 1)
    (hc : ∀ s X, ((book s X).card:ℝ) ≤ exp ((D:ℝ)^2/4)) :
    (1/2:ℝ)^D * (draw η I).prob (retained book j η K D u dec) ≤
      exp ((D:ℝ)^2/4) * massMean η K D u dec I := by
  have he := sum_le_sum (s := sets I D) fun s _ =>
    list_probability (K := K) (dec := dec) book j hu hn hc s
  rw [← mul_sum,← mul_sum,partition_prob (draw η I) (fun t => J η K t.1 (t.2 j)) _
    (fun s t => hit book η K D u dec t.1 s (t.2 j))] at he
  unfold retained massMean
  simp only [averageCoeff,E_sum_finset] at he ⊢
  exact he

theorem retained_probability (h : Scale d D (Fintype.card I) K L)
    (hdec : (draw η I).prob (fun t => ¬ Usable η K (fun x => x ≠ bad) dec j t) ≤ K^(-(5:ℝ)))
    (hu : ∀ a, Coeff (charVal a) (u a))
    (hbook : 1/2 ≤ (draw η I).prob (fun t => (J η K t.1 (t.2 j)).card ≤ D ∧
      t.2 j ∈ book (J η K t.1 (t.2 j)) t.1)) :
    1/4 ≤ (draw η I).prob (retained book j η K D u dec) := by
  have hf : K^(-(5:ℝ)) ≤ 1/4 := by
    rw [rpow_def_of_pos h.Kpos]
    have he : 4 * exp (log K * -(5:ℝ)) ≤ exp 0 :=
      Stretched.absorb_exp (by linarith only [h.logK])
    rw [exp_zero] at he
    linarith
  let μ := draw η I
  let U := Usable η K (fun x => x ≠ bad) dec j
  let R := retained book j η K D u dec
  have hr : 1/2 ≤ μ.prob R + μ.prob (fun t => ¬ U t) := by
    refine hbook.trans (le_trans ?_ (Stretched.prob_or μ R (fun t => ¬ U t)))
    apply Stretched.prob_mono_on
    intro t ht hp
    exact or_iff_not_imp_right.mpr fun hn =>
      ⟨(mem_sets _).mpr hp.1,ready_of_usable hu ht (not_not.mp hn) hp.1,hp.2⟩
  have he : μ.prob (fun t => ¬ U t) ≤ 1/4 := hdec.trans hf
  change 1/4 ≤ μ.prob R
  linarith only [hr,he]

end Lower
end LogRank.SolvableSquare
