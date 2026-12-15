module
public import LogRank.TangentArity.PolynomialTest
public import LogRank.Stretched.Events

/-! The test direction may depend on the observation. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω]
  [DecidableEq A] [DecidableEq I] {M L d : ℕ} {s : Site Ω}
  {H B : ℝ} {f : (A → I) → ℂ} {S : Finset A}

def trials (A : Type) [Fintype A] (L : ℕ) := Fintype.card A * L

def radius (A : Type) [Fintype A] (B : ℝ) (L : ℕ) :=
  (8 * (Fintype.card A:ℝ)) * B * scale (Fintype.card A) (trials A L)

structure Smooth (A : Type) [Fintype A] (s : Site Ω) (M L d : ℕ) (B : ℝ) : Prop where
  circ : Circular s d
  mesh : 0 < M
  length : 0 < L
  size : 16*Fintype.card A*B^2 ≤ (L:ℝ)
  degree : 2*trials A L*Fintype.card A ≤ d
  slots : 0 < Fintype.card A
  bound : 1 ≤ B

omit [DecidableEq A] in
lemma Smooth.positive (h : Smooth A s M L d B) :
    0 < trials A L := Nat.mul_pos h.slots h.length

omit [DecidableEq A] in
lemma Smooth.scale_pos (h : Smooth A s M L d B) :
    0 < scale (Fintype.card A) (trials A L) :=
  zero_lt_one.trans_le (scale_one h.slots h.positive)

omit [DecidableEq A] in
lemma Smooth.radius_pos (h : Smooth A s M L d B) : 0 < radius A B L := by
  have ht := h.scale_pos
  have hb := zero_lt_one.trans_le h.bound
  have hm := h.slots
  unfold radius
  positivity

theorem Smooth.selector (h : Smooth A s M L d B) (hh : 0 < H)
    (hf : JetBound f H B) (hS : S.Nonempty) (x : (Grid I M → Ω) → Ball I) :
    (draws s I M).E (fun z => ‖poly (jet f S (x z).val) (gaussian s z)‖) ≤
      (2*H*B^S.card) * scale (Fintype.card A) (trials A L)^S.card := by
  let q := (base I L).samples A
  let v (z) := (tilt L (x z)).samples A
  let g (z : A → Cloud I L) := part f S (point ∘ z)
  have hq : ∀ y, 0 < q y := full_samples _ full_base
  have hp : 0 < Fintype.card S := by rw [Fintype.card_coe]; exact card_pos.mpr hS
  have hm : Fintype.card S ≤ Fintype.card A := by rw [Fintype.card_coe]; exact card_le_univ S
  have hv (z) : cost (v z) q ≤ exp (trials A L) := cost_sample _ _ _
  have hb := zero_lt_one.trans_le h.bound
  have hw := test h.circ h.mesh h.positive h.degree hp hm q v hq hv g
    (show 0 ≤ 2*H*B^S.card by positivity) (fun z => hf.second hS h.length h.size (x z))
  rw [Fintype.card_coe,E_joint] at hw
  refine le_trans ?_ hw
  refine E_mono _ fun z _ => ?_
  rw [← smooth_mean f S (x z) h.length]
  exact norm_meanC_le _ _

def Bad (f : (A → I) → ℂ) (H R : ℝ) (S : Finset A) (g : I → ℂ) : Prop :=
  ∃ x : Ball I, H*R^S.card < ‖poly (jet f S x.val) g‖

theorem Smooth.bad_prob (h : Smooth A s M L d B) (hh : 0 < H)
    (hf : JetBound f H B) (hS : S.Nonempty) :
    (draws s I M).prob (fun z => Bad f H (radius A B L) S (gaussian s z)) ≤
      2*(1/(8*Fintype.card A : ℝ))^S.card := by
  have hx (z : Grid I M → Ω) : ∃ x : Ball I,
      Bad f H (radius A B L) S (gaussian s z) →
        H*(radius A B L)^S.card ≤ ‖poly (jet f S x.val) (gaussian s z)‖ := by
    by_cases h : Bad f H (radius A B L) S (gaussian s z)
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx.le⟩
    exact ⟨⟨0,by rw [cnorm_zero]; exact zero_le_one⟩,fun hg => (h hg).elim⟩
  choose x hx using hx
  have hw := Stretched.prob_markov (draws s I M)
    (fun z => norm_nonneg (poly (jet f S (x z).val) (gaussian s z))) _
    (fun z _ => hx z)
  refine le_of_mul_le_mul_left ((hw.trans (h.selector hh hf hS x)).trans
    (le_of_eq ?_)) (mul_pos hh (pow_pos h.radius_pos _))
  rw [radius,mul_pow,mul_pow,div_pow,one_pow]
  have h₀ : (8*Fintype.card A:ℝ)^S.card ≠ 0 := by have := h.slots; positivity
  field_simp



def Good (f : (A → I) → ℂ) (H R : ℝ) (g : I → ℂ) : Prop :=
  ∀ S : Finset A, S.Nonempty → ∀ x : Ball I, ‖poly (jet f S x.val) g‖ ≤ H*R^S.card

lemma nonempty_sum (A : Type) [Fintype A] [DecidableEq A] (r : ℝ) :
    (∑ S ∈ (univ : Finset (Finset A)).erase ∅, r^S.card) =
      (r+1)^Fintype.card A - 1 := by
  have h := sum_powers (univ : Finset A) r
  rw [powerset_univ,card_univ,← sum_erase_add _ _ (mem_univ ∅),card_empty,pow_zero] at h
  exact eq_sub_iff_add_eq.mpr h

theorem Smooth.good (h : Smooth A s M L d B) (hh : 0 < H)
    (hf : JetBound f H B) :
    1/2 ≤ (draws s I M).prob (fun z => Good f H (radius A B L) (gaussian s z)) := by
  let p := draws s I M
  let R := radius A B L
  let m := (Fintype.card A:ℝ)
  let r := 1/(8*m)
  have hm : 0 < m := Nat.cast_pos.mpr h.slots
  have hr : m*r = 1/8 := by unfold r; field_simp
  have hw : (r+1)^Fintype.card A ≤ 5/4 := by
    refine (pow_le_pow_left₀ (by unfold r; positivity) (add_one_le_exp r) _).trans ?_
    rw [← exp_nat_mul,hr]
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hp : p.prob (fun z => ¬ Good f H R (gaussian s z)) ≤ 1/2 := by
    let T := (univ : Finset (Finset A)).erase ∅
    let F (S : Finset A) (z : Grid I M → Ω) := Bad f H R S (gaussian s z)
    refine (p.prob_mono (Q := fun z => ∃ S ∈ T, F S z) ?_).trans
      ((Stretched.prob_union p T F).trans ?_)
    · intro z hz
      unfold Good at hz
      push Not at hz
      obtain ⟨S,hS,x,hx⟩ := hz
      exact ⟨S,mem_erase.mpr ⟨hS.ne_empty,mem_univ _⟩,x,hx⟩
    refine le_trans (b := ∑ S ∈ T, 2*r^S.card) ?_ ?_
    · exact sum_le_sum fun S hS => h.bad_prob hh hf (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
    · rw [← mul_sum,nonempty_sum]
      linarith only [hw]
  rw [Stretched.prob_not] at hp
  change 1/2 ≤ p.prob (fun z => Good f H R (gaussian s z))
  linarith only [hp]

end LogRank.TangentArity.Transport

